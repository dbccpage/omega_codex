import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.domain.component_boundary import (
    display,
    display_class_count,
    parent,
    stable,
    stable_class_count,
    witness_paths,
)


class TestComponentBoundary(unittest.TestCase):
    def test_five_paths_have_four_displays_and_five_stable_classes(self):
        paths = witness_paths()
        self.assertEqual(display_class_count(paths), 4)
        self.assertEqual(stable_class_count(paths), 5)

    def test_quoted_component_is_the_only_display_collision_and_parent_splits_it(self):
        paths = witness_paths()
        abc, quoted = paths[3], paths[4]
        self.assertEqual(display(abc), "A.B.C")
        self.assertEqual(display(quoted), display(abc))
        self.assertEqual(display(parent(abc)), "A.B")
        self.assertEqual(display(parent(quoted)), "A")
        self.assertFalse(stable(abc, quoted))
        for i in range(len(paths)):
            for j in range(i + 1, len(paths)):
                same_display = display(paths[i]) == display(paths[j])
                self.assertEqual(same_display, (i, j) == (3, 4))
                self.assertFalse(stable(paths[i], paths[j]))

    def test_empty_path_is_fixed_by_parent(self):
        empty = witness_paths()[0]
        self.assertEqual(display(empty), "")
        self.assertEqual(parent(empty), empty)


if __name__ == "__main__":
    unittest.main()
