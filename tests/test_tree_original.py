"""The public Tree (library/tree/tree.hpp) against the original experiments/library/cpp/tree/tree.hpp.

The original includes its dependencies relative to experiments/library/cpp, so the driver is compiled here with that
include directory (the component's own C++ test, tests/tree.cpp, is compiled by tools/check_public.py with the
repository root only). The original stores cost_depth_ as int and its build_ancestor fails on one vertex, so the
driver uses small costs and at least two vertices."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
from check_public import check_compiler


class TreeOriginalTests(unittest.TestCase):
    def test_public_matches_original(self):
        check_compiler()
        flags = ['-std=c++23', '-O1', '-g', '-Wall', '-Wextra', '-fsanitize=address,undefined',
                 '-fno-sanitize-recover=all', '-I', str(ROOT), '-I', str(ROOT / 'experiments/library/cpp')]
        with tempfile.TemporaryDirectory(prefix='tree-original-') as tmp:
            binary = Path(tmp) / 'tree_original'
            subprocess.run(['g++', *flags, str(ROOT / 'tests/imports/tree_original.cpp'), '-o', str(binary)],
                           check=True, timeout=300)
            subprocess.run([str(binary)], check=True, timeout=300)


if __name__ == '__main__':
    unittest.main()
