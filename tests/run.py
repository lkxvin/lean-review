#!/usr/bin/env python3
"""Run every test in this folder. No Lean, no AI; takes under a second.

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
    suite = unittest.defaultTestLoader.discover(str(HERE))
    # buffer=True: a test's own printing is shown only if it fails
    ok = unittest.TextTestRunner(verbosity=2, buffer=True).run(suite).wasSuccessful()
    sys.exit(0 if ok else 1)
