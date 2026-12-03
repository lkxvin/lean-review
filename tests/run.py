#!/usr/bin/env python3
"""Run every unit test: tests/test_*.py, tests/programs/test_*.py and tests/triggers/test_*.py.
No Lean, no AI; takes about 10 seconds. (The Mathlib test cases, tests/programs/excerpts/, are run
by their own run_tests.py.)

Usage (from lean-review/): python3 tests/run.py
"""
import pathlib
import sys
import unittest
import warnings

HERE = pathlib.Path(__file__).resolve().parent

if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
    warnings.simplefilter("ignore", ResourceWarning)   # the study's code leaves files to be closed
    # discover() does not go into folders without __init__.py, so each folder is named here
    suite = unittest.TestSuite()
    for folder in (HERE, HERE / "programs", HERE / "triggers"):
        sys.path.insert(0, str(folder))
        suite.addTests(unittest.TestLoader().discover(str(folder), top_level_dir=str(folder)))
    # buffer=True: a test's own printing is shown only if it fails
    ok = unittest.TextTestRunner(verbosity=2, buffer=True).run(suite).wasSuccessful()
    sys.exit(0 if ok else 1)
