"""Offline regression tests for full build progress. Run with python3 -I tools/port/test_status.py."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class ProgressTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.src = Path(tmp.name)
        for folder in ('GaussianModel', 'Results'):
            (self.src / folder).mkdir()
        (self.src / 'GaussianModel/A.lean').write_text('import Mathlib\n')
        (self.src / 'Results/B.lean').write_text('import GaussianModel.A\n')
        (self.src / 'Results/C.lean').write_text('import Mathlib\n')

    def report(self, summary=None, failed=False):
        errors = self.src / 'run.errors'
        errors.write_text('###### GaussianModel/A.lean\n1 files\n' if failed else '0 files\n')
        cmd = [sys.executable, '-I', Path(__file__).with_name('status.py'), errors, self.src]
        if summary is not None:
            cmd.append(summary)
        return subprocess.check_output(cmd, text=True).splitlines()

    def test_completed_builds(self):
        self.assertEqual(self.report('| full | 0 | 2 |  | 3 |'),
                         ['build 3 (100% of lines), fail 0, blocked 0'])
        lines = self.report('| full | 1 | 8 | 1024 | 1 |', failed=True)
        self.assertEqual(lines[0], 'build 1 (33% of lines), fail 1, blocked 1')
        self.assertEqual(lines[1].split(), ['1', 'GaussianModel.A'])

    def test_missing_or_inconsistent_evidence(self):
        for row in (None, '', '| full | 0 |', '| full | 1 | 9 | 1024 | 3 |',
                    '| full | 0 | 9 | 1024 | 2 |', '| custom | 0 | 9 | 1024 | 3 |'):
            with self.subTest(row=row):
                self.assertIn('build unknown', self.report(row)[0])

    def test_interruption_preserves_diagnostics(self):
        for row in ('', '| full | 124 | 60 | 1024 | 1 |', '| full | 134 | 8 | 1024 | 1 |',
                    '| full | 0 | 8 | 1024 | 1 |', '| full | 1 | 8 | 1024 | 2 |'):
            with self.subTest(row=row):
                lines = self.report(row, failed=True)
                self.assertIn('build unknown', lines[0])
                self.assertIn('fail 1, blocked 1', lines[0])
                self.assertEqual(lines[1].split(), ['1', 'GaussianModel.A'])


if __name__ == '__main__':
    unittest.main()
