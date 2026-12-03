"""Triggers (triggers.json): for every convention with a trigger, a made-up file where it must
fire and one where it must stay quiet. No Lean, no AI: text searches read the file, declaration
searches read a made-up declaration export."""
import json
import pathlib
import tempfile
import unittest

import helpers
import program_checks as pc
from cov import DeclIndex, Source, load_decls

TRIGGERS = json.loads(pc.TRIGGERS.read_text())["triggers"]

# id: (text where it fires, text where it is quiet); None for "quiet": the trigger always fires
TEXT = {
    "C68": ("theorem t : True := by\n  trivial\n", "theorem t : True := trivial\n"),
    "C105": ("example : True := by simp\n", "example : True := trivial\n"),
    "C116": ("example (h : a = b) : b = a := by rw [h]\n", "example : True := trivial\n"),
    "C126": ("example : True := by simp only [] at h\n", "example : True := trivial\n"),
    "C173": ("example : True := by refine trivial\n", "example : True := trivial\n"),
    "C177": ("example : a = a := by rw [h]\n", "example : True := by trivial\n"),
    "C183": ("example : True := by\n  have h : True := trivial\n  exact h\n", "example : True := trivial\n"),
    "C190": ("example : p → p := by\n  intro h\n  exact h\n", "example : True := trivial\n"),
    "C199": ("example : True := by trivial\n", "example : True := trivial\n"),
    "C204": ("example : True := by apply trivial\n", "example : True := by exact trivial\n"),
    "C222": ("example : 2 + 2 = 4 := by decide\n", "example : 2 + 2 = 4 := rfl\n"),
    "C259": ("def f : Nat → Nat := fun x ↦ x\n", "def f (x : Nat) : Nat := x\n"),
    "C263": ("example : True := by\n  letI := 1\n  trivial\n", "example : True := trivial\n"),
    "C264": ("import Foo\n", None),
    "C281": ("theorem a : True := trivial\n\ntheorem b : True := trivial\n",
             "theorem a : True := trivial\n"),
    "C292": ("def g := f <| 1\n", "def g := f 1\n"),
    "C298": ("example (p : A × B) := f p |>.1\n", "example (p : A × B) := p\n"),   # after |> too
    "C300": ("theorem t : 1 = 1 := by rfl\n", "theorem t : 1 = 1 := by simp\n"),
    "C388": ("/-- A docstring. -/\ndef f := 1\n", "-- a plain comment\ndef f := 1\n"),
    "C609": ("structure S extends A, B where\n", "structure S extends A where\n"),
    "C614": ("@[trans] theorem t : True := trivial\n", "theorem t : True := trivial\n"),
    "C735": ("import Mathlib.Data.Nat\n", "def f := 1\n"),
    "C753": ("def f := 1\n", None),
    "C770": ("def T := ∀ n : Nat, Fin n\n", "def T := Nat\n"),
    "C101": ("@[simp] theorem t : True := trivial\n", "theorem t : True := trivial\n"),
    "C107": ("@[nolint simpNF] theorem t : True := trivial\n", "theorem t : True := trivial\n"),
}

INST = {"bi": "inst", "class": "Fintype", "head": "Fintype", "prop": False}
EXPL = {"bi": "explicit", "class": None, "head": "Nat", "prop": False}
# id: (declaration where it fires, declaration where it is quiet), as helpers.decl arguments
DECL = {
    "C299": (dict(name="A.f", kind="def"), dict(name="A.t", kind="theorem")),
    "C328": (dict(name="A.foo_iff_bar", kind="theorem", concl="Eq"),
             dict(name="A.foo_eq_bar", kind="theorem", concl="Eq")),
    "C333": (dict(name="A.f", kind="abbrev"), dict(name="A.t", kind="theorem")),
    "C345": (dict(name="A.t", kind="theorem", concl="Function.Injective"),
             dict(name="A.t", kind="theorem", concl="Eq")),
    "C369": (dict(name="A.f", kind="def"), dict(name="A.f", kind="def", private=True)),
    "C432": (dict(name="A.t", kind="theorem"), dict(name="A.i", kind="def", instance=True)),
    "C568": (dict(name="A.t", kind="theorem", binders=[INST, EXPL]),
             dict(name="A.t", kind="theorem", binders=[EXPL])),
    "C598": (dict(name="A.t", kind="theorem", binders=[INST]),
             dict(name="A.t", kind="theorem", binders=[EXPL])),
    "C605": (dict(name="A.i", kind="def", instance=True), dict(name="A.f", kind="def")),
    "C660": (dict(name="A.t", kind="theorem"), dict(name="A.t", kind="theorem", private=True)),
}


def fires(cid, text, decl=None):
    """Whether cid's trigger matches a made-up file `text` (and one made-up declaration)."""
    with tempfile.TemporaryDirectory() as tmp:
        root = pathlib.Path(tmp)
        (root / "T.lean").write_text(text)
        idx = DeclIndex({})
        if decl is not None:
            d = {"concl": "", "binders": [], **decl}
            helpers.write_decls(root / "d.jsonl", [helpers.decl(line=1, end_line=1, **d)])
            idx = DeclIndex(load_decls(str(root / "d.jsonl")))
        res = pc.run_side(TRIGGERS[cid]["search"], str(root), "T.lean",
                          {"T.lean": Source(str(root), "T.lean")}, idx, decl is not None)
    assert res["status"] in ("pass", "flags"), (cid, res)
    return res["status"] == "flags"


class TestTriggers(unittest.TestCase):
    def test_every_trigger_is_tested(self):
        self.assertEqual(set(TRIGGERS), set(TEXT) | set(DECL))

    def test_every_trigger_is_bin_1(self):
        bins = {f"C{c['id']}": c["bin"] for c in json.loads(pc.SORTED.read_text())}
        self.assertEqual({bins[c] for c in TRIGGERS}, {1})
        self.assertEqual(len(TRIGGERS), 36)

    def test_text(self):
        for cid, (yes, no) in TEXT.items():
            with self.subTest(cid):
                self.assertTrue(fires(cid, yes), "should fire")
                if no is not None:
                    self.assertFalse(fires(cid, no), "should stay quiet")

    def test_declarations(self):
        for cid, (yes, no) in DECL.items():
            with self.subTest(cid):
                self.assertTrue(fires(cid, "-- a file\n", yes), "should fire")
                self.assertFalse(fires(cid, "-- a file\n", no), "should stay quiet")


if __name__ == "__main__":
    unittest.main()
