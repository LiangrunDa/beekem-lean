module

public import Proofs.BeeKEM.Security.PhaseCostTeachCache

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

variable {m q B W p t h b u : Nat} {P : Suite} {C : Plan m q B W}

def scan (T : Fin t → Entry m q B W) (i : Fin B) (c : Cell m q W) : Tick Bool :=
  testSome t fun j ↦ (T j).mark i c

theorem scan_value (Y : Fin t → Trace m) (i : Fin B) (c : Cell m q W) :
    (scan (fun j ↦ snapshot C (Y j)) i c).value = (List.finRange t).any fun j ↦ C.mark (Y j) i c := by
  simp only [scan,testSome_value,mark_value]

theorem scan_steps (T : Fin t → Entry m q B W) (i : Fin B) (c : Cell m q W) :
    (scan T i c).steps ≤ testBound t (compareCost B W) :=
  testSome_steps fun _ ↦ le_rfl

namespace Code

variable (U : Code C) (P : Suite) (h : Nat) (T : Fin t → Entry m q B W)
    {Y : Fin t → Trace m} (ok : T = fun j ↦ snapshot C (Y j))

def install : Routine (C.learn P h Y) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial i u _ := scan T i (.inl u)
  read i s _ _ xs :=
    let f := U.field.run s xs
    let r := scan T i (.inr (s,f.value))
    ⟨r.value,f.steps+r.steps+3⟩
  initial_value i a _ := by
    simp only [ok,scan_value,Plan.learn]
  read_value i s _ _ xs := by
    simp only [ok,scan_value,U.field.value,Plan.learn]

def cost (q t B W p : Nat) := Slicer.price q + p + testBound t (compareCost B W) + 3

theorem install_within (fast : U.Within p) {u : Nat} (cap : cost q t B W p ≤ u) :
    (U.install P h T ok).Within u where
  slice s xs len views := (Slicer.through_within s xs len views).trans
    (le_trans (by unfold cost; omega) cap)
  use _ _ := (show 1 ≤ cost q t B W p from by unfold cost; omega).trans cap
  initial i a _ := (scan_steps T i (.inl a)).trans (le_trans (by unfold cost; omega) cap)
  read i s _ _ xs len views :=
    (Nat.add_le_add_right (Nat.add_le_add (fast.field s xs len views)
      (scan_steps T i (.inr (s,(U.field.run s xs).value)))) 3).trans
        (le_trans (by unfold cost; omega) cap)

theorem cost_poly {q t B W p : Nat → Nat} (pq : PolyBound q) (pt : PolyBound t)
    (pb : Short B) (pw : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ cost (q z) (t z) (B z) (W z) (p z)) :=
  let lookup := test_poly pt ((PolyBound.add pb pw).add (PolyBound.const 12))
  (((Slicer.price_poly pq).add pp).add lookup).add (PolyBound.const 3)

end Code

variable (P : Suite) (h : Nat)
    (D : Tick (Code C)) (S : Tick (Fin t → Trace m)) {Y : Fin t → Trace m} (ok : S.value = Y)

def emit : Tick (Routine (C.learn P h Y)) :=
  let data := D.value.train S.value
  let exact := (D.value.train_value S.value).trans
    (congrArg (fun ys j ↦ snapshot C (ys j)) ok)
  ⟨D.value.install P h data.value exact,D.steps+S.steps+data.steps+5⟩

def effort (m q t B W p b : Nat) :=
  p + b + Code.trainCost m q t p + 5 + Code.cost q t B W p

theorem emit_steps (load : D.steps ≤ p) (fast : D.value.Within p)
    (read : S.steps ≤ b) (len : TraceCode.Sized q S.value) :
    (emit P h D S ok).steps ≤ effort m q t B W p b :=
  (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add load read)
    (D.value.train_steps fast len)) 5).trans (Nat.le_add_right _ _)

theorem emit_within (fast : D.value.Within p) (b : Nat) :
    (emit P h D S ok).value.Within (effort m q t B W p b) :=
  D.value.install_within _ _ _ ((D.value.train_value S.value).trans
    (congrArg (fun ys j ↦ snapshot C (ys j)) ok)) fast (Nat.le_add_left _ _)

theorem effort_poly {m q t B W p b : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pt : PolyBound t)
    (pB : Short B) (pW : Short W) (pp : PolyBound p) (pb : PolyBound b) :
    PolyBound (fun z ↦ effort (m z) (q z) (t z) (B z) (W z) (p z) (b z)) :=
  (((pp.add pb).add (Code.train_poly pm pq pt pp)).add (PolyBound.const 5)).add
    (Code.cost_poly pq pt pB pW pp)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
