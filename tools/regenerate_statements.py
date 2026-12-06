"""Regenerate verification/statements.json after a reviewed change of public theorems.

Review the diff of the proposition and definition closure before committing.
Use the full Proofs import environment so generated equation lemmas have the
same owners as in the final audit. Export only the statement closure.
"""

import argparse
import json
import os
import subprocess
import tempfile

from offline import disable_network
from proof_security import ROOT, statement_contract
from public import registry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--accept-changed', action='store_true')
    args = parser.parse_args()
    disable_network()
    env = os.environ.copy()
    env['ELAN_HOME'] = str(ROOT / '.tools/elan')
    env.setdefault('LEAN_NUM_THREADS', '1')
    lake = str(ROOT / '.tools/elan/bin/lake')
    modules = {entry['proof'].removesuffix('.lean').replace('/', '.') for entry in registry().values()}

    subprocess.run([lake, 'build', 'Proofs'], cwd=ROOT, env=env, check=True)
    with tempfile.TemporaryFile(mode='w+t', encoding='utf-8') as output:
        subprocess.run([lake, 'env', 'lean', '--run', str(ROOT / 'verification/InspectEnvironment.lean'),
                        'Proofs', '--statement-modules', *sorted(modules)],
                       cwd=ROOT, env=env, check=True, stdout=output)
        output.seek(0)
        rows = {row['name']: row for row in map(json.loads, output)}

    roots = sorted(name for name, row in rows.items() if row['kind'] == 'theorem'
                   and row['module'] in modules and name.startswith('Proofs.'))
    new = statement_contract(rows, roots)
    path = ROOT / 'verification/statements.json'
    old = json.loads(path.read_text())
    changed = [name for name in old['declarations']
               if name in new['declarations'] and old['declarations'][name] != new['declarations'][name]]
    removed = len(set(old['declarations']) - set(new['declarations']))
    print(f"roots {len(old['roots'])} -> {len(new['roots'])}; declarations {len(old['declarations'])} -> {len(new['declarations'])}; removed {removed}; changed existing: {changed}")
    if changed and not args.accept_changed:
        raise SystemExit('existing reviewed statements changed; review before regenerating')
    path.write_text(json.dumps(new, indent=2) + '\n')


if __name__ == '__main__':
    main()
