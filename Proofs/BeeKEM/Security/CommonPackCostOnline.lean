module

public import Proofs.BeeKEM.Security.CommonPackCostScanner

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Compile (Source AccessCode)
open Lottery.Retry.Compile.Entry (unpack unpack_value)
open ScanRows (group row index)

namespace Routine

variable {m q B p c u : Nat} {D : Online m q B} {cut : Slice m q} {use : Access m}
    (V : Routine D) (T : Slicer cut) (pos : 0 < B) (k : Nat) (U : AccessCode use)
    (t : Transcript (User m)) (i : Fin B) (s : Slot q) (r : Fin (B*2^(q+1)))

def decision : Tick Bool :=
  let window := T.take s t.log
  let value := V.read i s window.value
  ⟨value.value,window.steps+value.steps+3⟩

theorem decision_value :
    (V.decision T t i s).value = (D.planWith cut).decisions i t s := by
  simp only [decision,T.value,V.read_value,Online.planWith]

theorem decision_steps (cheap : V.Within p) (clip : T.Within c)
    (len : t.log.length ≤ q+1) (ok : ViewBound t.log (q+1)) :
    (V.decision T t i s).steps ≤ c+p+3 := by
  have lim := T.limits s t.log len ok
  exact Nat.add_le_add_right (Nat.add_le_add (clip s _ len ok) (cheap.read i s _ lim.1 lim.2)) 3

def source : Source ((D.planWith cut).menu pos t) :=
  Source.byBits V.initial (V.decision T t) V.initial_value (V.decision_value T t)

def maskCost (m q p c : Nat) := Source.cache m q (c+p+3)

theorem source_within (cheap : V.Within p) (clip : T.Within c)
    (len : t.log.length ≤ q+1) (ok : ViewBound t.log (q+1)) :
    (V.source T pos t).Within (maskCost m q p c) :=
  Source.byBits_within _ _ _ _ (fun i x ↦ (cheap.initial i x).trans (by omega))
    (fun i s ↦ V.decision_steps T t i s cheap clip len ok)

def build : Tick (Mask m q) :=
  let z : Fin B × Fin (2^(q+1)) := finProdFinEquiv.symm r
  let users := Cost.Path.table (V.initial z.1)
  let flags := unpack z.2
  ⟨⟨users.value,flags.value⟩,users.steps+flags.steps+8⟩

theorem build_value :
    (V.build r).value = (D.planWith cut).mask r := by
  simp only [build,table_value,V.initial_value,unpack_value]
  rfl

def buildCost (m q p : Nat) := fillBound (m+1) p + fillBound (q+1) 8 + 8

theorem build_steps (cheap : V.Within p) :
    (V.build r).steps ≤ buildCost m q p := by
  simp only [build,unpack,buildCost]
  apply Nat.add_le_add_right _ 8
  apply Nat.add_le_add (table_steps (cheap.initial _))
  apply table_steps
  exact fun _ ↦ le_rfl

def test : Tick Bool :=
  let groupId := group r
  let source := V.source T pos t
  let found := source.seek U k t
  let mask := source.build groupId
  let number := binary mask.value.row
  let selected := finProdFinEquiv (groupId,number.value)
  ⟨decide (found.value = some groupId) && decide (r = selected),
    found.steps+4+mask.steps+number.steps+12⟩

theorem test_value :
    (V.test T pos k U t r).value =
      let J := (D.planWith cut).earliest pos k use
      (J.ok t && J.choose t r) := by
  simp only [test,Source.seek_eq,Source.correct,binary_value,Bool.and_assoc]
  let first := (D.planWith cut).first pos k use t
  have sym : decide (first = group r) = decide (group r = first) := by
    apply Bool.eq_iff_iff.mpr
    simp only [eq_comm]
  exact congrArg (fun w ↦ ((D.planWith cut).menu pos t).chosen k use t &&
    (w && decide (r = (D.planWith cut).label (group r) t))) sym

def testCost (m q B p c u : Nat) :=
  let a := maskCost m q p c
  Source.price m q B a u + a + (18*(q+1)+4) + 12

theorem test_steps (cheap : V.Within p) (clip : T.Within c) (read : U.Within u)
    (len : t.log.length ≤ q+1) (ok : ViewBound t.log (q+1)) :
    (V.test T pos k U t r).steps ≤ testCost m q B p c u := by
  have src := V.source_within T pos t cheap clip len ok
  have seek := (V.source T pos t).seek_steps U k t src read len ok
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add seek (src (group r)))
    (binary_steps _)) 12

def program : Program ((D.planWith cut).earliest pos k use) where
  build := V.build
  test r tr := V.test T pos k U tr r
  build_value := fun r ↦ V.build_value (cut := cut) r
  test_value r tr := V.test_value T pos k U tr r

def price (m q B p c u : Nat) := buildCost m q p + testCost m q B p c u

theorem program_within (cheap : V.Within p) (clip : T.Within c) (read : U.Within u) :
    (V.program T pos k U).Within (price m q B p c u) where
  build r := (V.build_steps r cheap).trans (Nat.le_add_right _ _)
  test r t len ok := (V.test_steps T pos k U t r cheap clip read len ok).trans
    (Nat.le_add_left _ _)

theorem price_poly {m q B p c u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound B) (pp : PolyBound p) (pc : PolyBound c) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (B z) (p z) (c z) (u z)) :=
  let width := pq.add (PolyBound.const 1)
  let users := fill_poly (pm.add (PolyBound.const 1)) pp
  let build := (users.add (fill_poly width (PolyBound.const 8))).add (PolyBound.const 8)
  let a := Source.cache_poly pm pq ((pc.add pp).add (PolyBound.const 3))
  let pick := Source.price_poly pm pq pb a pu
  let bits := ((PolyBound.const 18).mul width).add (PolyBound.const 4)
  build.add (((pick.add a).add bits).add (PolyBound.const 12))

end Routine

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
