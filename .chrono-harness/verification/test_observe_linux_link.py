"""Keep the original unittest selectors for the native observer checks."""
import subprocess
import sys
import unittest
from pathlib import Path


class ObserveLinuxLinkTests(unittest.TestCase):
    def _run_native(self):
        executable = Path(__file__).with_name("link-observer") / "bin" / sys.platform / "observe-linux-link"
        subprocess.run([executable, "--unittest", self._testMethodName], check=True)

    def test_observes_executed_linker_and_preserves_raw_outputs(self):
        self._run_native()

    def test_commit_comes_from_the_checkout_and_must_match_a_release_request(self):
        self._run_native()

    def test_records_when_the_release_has_no_compiler_alias(self):
        self._run_native()

    def test_checks_compiler_digest_drift_on_a_copy_of_the_declaration(self):
        self._run_native()

    def test_rejects_a_different_mise_selection_before_running_verus(self):
        self._run_native()

    def test_retains_failed_proof_status_and_stderr(self):
        self._run_native()

    def test_disappearing_non_temporary_dependency_fails_observation(self):
        self._run_native()


if __name__ == "__main__":
    unittest.main()
