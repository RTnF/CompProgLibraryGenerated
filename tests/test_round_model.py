"""The rounding model roundP (Proofs/Cpp/Lib/Real.lean) against the hardware's float, double and long double
+ - * / (tests/round/round_hw.cpp prints exact operands and results; tests/round/RoundCheck.lean recomputes them)."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'verifier'))
from check_public import check_compiler
from lean_env import lean_environment


class RoundModelTests(unittest.TestCase):
    def test_round_matches_hardware(self):
        check_compiler()
        with tempfile.TemporaryDirectory(prefix='round-model-') as tmp:
            binary = Path(tmp) / 'round_hw'
            subprocess.run(['g++', '-std=c++23', '-O0', '-ffloat-store', str(ROOT / 'tests/round/round_hw.cpp'),
                            '-o', str(binary)], check=True, timeout=300)
            data = subprocess.run([str(binary)], check=True, capture_output=True, text=True, timeout=300).stdout
            lake, env = lean_environment()
            result = subprocess.run([lake, 'env', 'lean', '--run', str(ROOT / 'tests/round/RoundCheck.lean')],
                                    cwd=ROOT, env=env, input=data, capture_output=True, text=True, timeout=1200)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
