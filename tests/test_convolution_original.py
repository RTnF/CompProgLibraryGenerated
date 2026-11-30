"""The public convolution (library/fps/convolution.hpp) against the original experiments/library/cpp/fps/convolution.hpp.

The original includes its dependencies relative to experiments/library/cpp, so the driver is compiled here with that
include directory (the component's own C++ test, tests/convolution.cpp, is compiled by tools/check_public.py with the
repository root only). The original shifts `1 << x` in countr_zero_constexpr, so it is compared below 2^31."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
from check_public import check_compiler


class ConvolutionOriginalTests(unittest.TestCase):
    def test_public_matches_original(self):
        check_compiler()
        flags = ['-std=c++23', '-O1', '-g', '-Wall', '-Wextra', '-fsanitize=address,undefined',
                 '-fno-sanitize-recover=all', '-I', str(ROOT), '-I', str(ROOT / 'experiments/library/cpp')]
        with tempfile.TemporaryDirectory(prefix='convolution-original-') as tmp:
            binary = Path(tmp) / 'convolution_original'
            subprocess.run(['g++', *flags, str(ROOT / 'tests/imports/convolution_original.cpp'), '-o', str(binary)],
                           check=True, timeout=300)
            subprocess.run([str(binary)], check=True, timeout=300)


if __name__ == '__main__':
    unittest.main()
