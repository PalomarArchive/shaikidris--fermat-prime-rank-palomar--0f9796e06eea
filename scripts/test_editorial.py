"""Exercise the release check on isolated copies of the public accounts."""
from hashlib import sha256
import json
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory
import unittest

import yaml

from check_editorial import check_account


class ReviewTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        repo = Path(__file__).resolve().parents[1]
        for name in ("abstract-coverage.json", "formalization.yaml", "comparator.json",
                     "README.md", "Challenge.lean", "Solution.lean", "SOURCE_PROVENANCE.md",
                     "LOCAL_VERIFICATION.md", "lake-manifest.json", "lakefile.toml", "lean-toolchain"):
            copyfile(repo / name, self.root / name)
        self.record = self.root / "abstract-coverage.json"
        self.data = json.loads(self.record.read_text())

    def check(self):
        text = yaml.safe_load((self.root / "formalization.yaml").read_text())
        return check_account(self.root, text["project"]["description"])

    def test_current_selection(self):
        self.assertEqual(self.check()["selected_theorems"], 3)

    def test_missing_review(self):
        self.record.unlink()
        with self.assertRaises(FileNotFoundError):
            self.check()

    def test_changed_readme(self):
        path = self.root / "README.md"
        path.write_text(path.read_text() + "\nAdditional claim.\n")
        with self.assertRaisesRegex(ValueError, "files changed"):
            self.check()

    def test_omission_after_hash_update(self):
        path = self.root / "formalization.yaml"
        before = path.read_text()
        after = before.replace("Uniformly over 0 <= alpha <= 1", "For all alpha")
        self.assertNotEqual(before, after)
        path.write_text(after)
        self.data["input_sha256"]["metadata"] = sha256(path.read_bytes()).hexdigest()
        self.record.write_text(json.dumps(self.data))
        with self.assertRaisesRegex(ValueError, "bit-cell-transition"):
            self.check()

    def test_missing_or_duplicated_theorem(self):
        self.data["families"][0]["theorems"] = self.data["families"][1]["theorems"]
        self.record.write_text(json.dumps(self.data))
        with self.assertRaisesRegex(ValueError, "exactly one"):
            self.check()


if __name__ == "__main__":
    unittest.main()
