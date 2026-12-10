"""Check the std::map translation boundary: iterators are positions, so that stale ones must be rejected."""

from pathlib import Path
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verifier"))
import lean_translate as translator

HEADER = """#include <map>
namespace cp {
template <class T> class S {
  std::map<T, T> m;

public:
  S() {}
  T f(T k) {
    auto it = m.upper_bound(k);
    T r = k;
    while (it != m.end()) {
      r = it->second;
      it = m.erase(it);
    }
    m[k] = r;
    return r;
  }
};
}
"""


class OrderedMapTests(unittest.TestCase):
    def translate(self, text):
        with tempfile.TemporaryDirectory(prefix="ordered-map-model-") as directory:
            source = Path(directory) / "ordered_map.hpp"
            source.write_text(text)
            return translator.translate_file(source, [])

    def test_accepts(self):
        text = self.translate(HEADER)
        for operation in ("omapUpper", "omapEnd", "omapSecond", "omapErase", "omapSet"):
            self.assertIn(f"Cpp.{operation}", text)

    def test_non_template_class(self):
        # The AST resolves the operators of the iterator: `auto` is spelled `iterator` and `->` is a call.
        text = self.translate("""#include <map>
namespace cp {
class S {
  std::map<long long, int> m;

public:
  S() {}
  int f(long long k) {
    int r = 0;
    auto it = m.lower_bound(k);
    if (!(it == m.end()) && it->first == k) {
      r = it->second;
    } else {
      m[k] = r;
    }
    return r;
  }
};
}
""")
        for operation in ("omapLower", "omapEnd", "omapFirst", "omapSecond", "omapSet"):
            self.assertIn(f"Cpp.{operation}", text)

    def test_rejects(self):
        changes = [
            # an insertion may shift the positions behind an iterator
            ("return r;", "return it->second;", "used after an insertion"),
            ("r = it->second;", "r = it->second; m[r] = k;", "inside this loop"),
            ("while (it != m.end()) {", "for (int i = 0; i < 3; i++) {", "inside this loop"),
            # a copy of an iterator is not updated by erase
            ("T r = k;", "T r = k; auto it2 = m.begin();", "at most one std::map iterator"),
            ("T r = k;", "T r = k; auto it2 = it;", "at most one std::map iterator"),
            ("it = m.erase(it);", "m.erase(it);", "."),
            ("it = m.erase(it);", "it = m.upper_bound(r);", "assignment to a std::map or its iterator"),
            ("it = m.erase(it);", "it = m.erase(m.begin());", "erase other than"),
            ("it != m.end()", "it - m.end() != 0", "operation on std::map iterators"),
            ("T r = k;", "T r = k; f(k);", "after the declaration of a std::map iterator"),
            ("T r = k;", "T r = k; m = std::map<T, T>();", "construct"),
            ("T r = k;", "T r = m[k];", "subscript"),
            ("std::map<T, T> m;", "std::map<T, T, std::greater<T>> m;", "default comparator and allocator"),
        ]
        for before, after, diagnostic in changes:
            with self.subTest(change=after):
                self.assertEqual(HEADER.count(before), 1)
                with self.assertRaisesRegex(translator.Unsupported, diagnostic):
                    self.translate(HEADER.replace(before, after))


if __name__ == "__main__":
    unittest.main()
