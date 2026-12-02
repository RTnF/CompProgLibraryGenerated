"""The public library3 algebraic structures (library/algebraic_structure/*_library3.hpp) against the originals
experiments/library3/cpp/AlgebraicStructure/*.hpp.

The originals include their dependencies relative to experiments/library3/cpp, so the driver is compiled here with that
include directory (the components' own C++ tests are compiled by tools/check_public.py with the repository root
only). The comparison covers every member on long long and double values."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
from check_public import check_compiler


class Library3OriginalTests(unittest.TestCase):
    def test_public_matches_original(self):
        check_compiler()
        flags = ['-std=c++23', '-O1', '-g', '-Wall', '-Wextra', '-fsanitize=address,undefined',
                 '-fno-sanitize-recover=all', '-I', str(ROOT), '-I', str(ROOT / 'experiments/library3/cpp')]
        with tempfile.TemporaryDirectory(prefix='library3-original-') as tmp:
            binary = Path(tmp) / 'library3_original'
            subprocess.run(['g++', *flags, str(ROOT / 'tests/imports/library3_original.cpp'), '-o', str(binary)],
                           check=True, timeout=300)
            subprocess.run([str(binary)], check=True, timeout=300)


if __name__ == '__main__':
    unittest.main()
