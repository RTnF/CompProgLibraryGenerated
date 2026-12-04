"""Regenerate verification/statements.json after a reviewed change of public theorems.

Review the diff of the proposition and definition closure before committing.

Without arguments the whole `Proofs` environment is inspected. With `--modules M ...` only the listed proof modules
are imported and inspected, and their roots and statement closures are merged into the existing contract; this keeps
the memory to that of the new components instead of the whole library (use it when adding components). Equation
lemmas already in the contract keep their recorded value (their owning module depends on the imported set); the
full gate still audits the merged contract against the whole environment.
"""

import json
import os
import subprocess
import sys

from offline import disable_network
from proof_security import ROOT, load_policy, statement_contract
from public import registry


def inspect(lake, env, module, entries):
    result = subprocess.run([lake, 'env', 'lean', '--run', str(ROOT / 'verification/InspectEnvironment.lean'),
        module, *[entry['name'] for entry in entries]], cwd=ROOT, env=env, check=True,
        capture_output=True, text=True)
    return {row['name']: row for row in map(json.loads, result.stdout.splitlines())}


def equation_lemma(name):
    last = name.rsplit('.', 1)[-1]
    return last == 'eq_def' or (last.startswith('eq_') and last[3:].isdigit())


def base_in(rows, name, owners):
    """An equation lemma realized in a proof module is owned by it in the whole environment only when its definition
    is in that module or in the component's own model (imported by nothing else); a definition shared with other
    components may have been realized by an earlier module of the full import order."""
    base = name.rsplit('.', 1)[0]
    return base in rows and rows[base]['module'] in owners


def main():
    disable_network()
    args = sys.argv[1:]
    accept = '--accept-changed' in args
    selected = []
    if '--modules' in args:
        selected = [arg for arg in args[args.index('--modules') + 1:] if not arg.startswith('--')]
        if not selected:
            raise SystemExit('--modules needs at least one proof module')
    entries = load_policy(ROOT / 'verification/allowed_axioms.json')
    env = os.environ.copy()
    env['ELAN_HOME'] = str(ROOT / '.tools/elan')
    env.setdefault('LEAN_NUM_THREADS', '1')
    lake = str(ROOT / '.tools/elan/bin/lake')
    modules = {entry['proof'].removesuffix('.lean').replace('/', '.') for entry in registry().values()}
    owners = {entry['proof'].removesuffix('.lean').replace('/', '.'):
              {entry['proof'].removesuffix('.lean').replace('/', '.'), entry['model'].removesuffix('.lean').replace('/', '.')}
              for entry in registry().values()}
    path = ROOT / 'verification/statements.json'
    old = json.loads(path.read_text())
    if selected:
        unknown = sorted(set(selected) - modules)
        if unknown:
            raise SystemExit(f'not registered proof modules: {unknown}')
        subprocess.run([lake, 'build', *selected], cwd=ROOT, env=env, check=True)
        roots, declarations = set(old['roots']), dict(old['declarations'])
        changed = []
        for module in selected:
            rows = inspect(lake, env, module, entries)
            module_roots = sorted(name for name, row in rows.items() if row['kind'] == 'theorem'
                                  and row['module'] == module and name.startswith('Proofs.')
                                  and (not equation_lemma(name) or base_in(rows, name, owners[module])))
            part = statement_contract(rows, module_roots)
            del rows
            roots.update(part['roots'])
            for name, value in part['declarations'].items():
                if name in old['declarations'] and old['declarations'][name] != value:
                    # equation lemmas (`f.eq_1`, `f.eq_def`) are realized on demand; their owning module is the first
                    # importing module that realized them, so a partial environment may attribute them elsewhere.
                    # Keep the value of the full environment for those; any other difference is a real change.
                    if equation_lemma(name):
                        continue
                    changed.append(name)
                declarations[name] = value
        new = {"schema_version": 1, "roots": sorted(roots), "declarations": dict(sorted(declarations.items()))}
    else:
        subprocess.run([lake, 'build'], cwd=ROOT, env=env, check=True)
        rows = inspect(lake, env, 'Proofs', entries)
        roots = sorted(name for name, row in rows.items() if row['kind'] == 'theorem'
                       and row['module'] in modules and name.startswith('Proofs.'))
        new = statement_contract(rows, roots)
        changed = [name for name in old['declarations']
                   if name in new['declarations'] and old['declarations'][name] != new['declarations'][name]]
    removed = len(set(old['declarations']) - set(new['declarations']))
    print(f"roots {len(old['roots'])} -> {len(new['roots'])}; declarations {len(old['declarations'])} -> {len(new['declarations'])}; removed {removed}; changed existing: {changed}")
    if changed and not accept:
        raise SystemExit('existing reviewed statements changed; review before regenerating')
    path.write_text(json.dumps(new, indent=2) + '\n')


if __name__ == '__main__':
    main()
