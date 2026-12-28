module

public import Proofs.BeeKEM.Security.PhaseCostClosureIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter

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

open Teach.Meter (Code Codes Fast compareCost)
open Pack (Labeling Feature)
open Pack.Labeling (Cells Cache sameLog)
open Cost (someOf someOf_steps scanBound scan_poly)
open Select.Meter.Log (some_value)

variable {m q B W t h p u b : Nat} {P : Suite} {C : Plan m q B W}

def tally : List (Query (User m)) → Tick Nat
  | [] => ⟨0,1⟩
  | a :: xs =>
    let r := tally xs
    ⟨(if a.isChallenge then 1 else 0) + r.value,r.steps+5⟩

theorem tally_value (xs : List (Query (User m))) : (tally xs).value = challengeCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [tally,ih,challengeCount_cons]

theorem tally_steps (xs : List (Query (User m))) : (tally xs).steps = 5*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [tally,ih,List.length_cons]; omega

def decideRow (early : Bool) (xs : List (Query (User m))) (bit : Bool) : Tick Bool :=
  if early then
    let n := tally xs
    ⟨(n.value == 0) && bit,n.steps+4⟩
  else ⟨bit,1⟩

theorem decideRow_value (early : Bool) (xs : List (Query (User m))) (bit : Bool) :
    (decideRow early xs bit).value =
      if early then (challengeCount xs == 0) && bit else bit := by
  cases early <;> simp [decideRow,tally_value]

theorem decideRow_steps (early : Bool) (xs : List (Query (User m))) (bit : Bool)
    (len : xs.length ≤ q+1) : (decideRow early xs bit).steps ≤ 5*(q+1)+5 := by
  cases early <;> simp [decideRow,tally_steps]
  omega

def policy (early : Bool) (P : Suite) (h : Nat) (C : Plan m q B W)
    (Y : Fin t → Trace m) : Policy P m q h B where
  pos := C.pos
  slice := Pack.throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial i u _ := (data C Y).train.online.initial i u
  read i s _ _ xs :=
    let bit := (data C Y).train.online.read i s (Feature.key m (C.field.get s xs))
    if early then (challengeCount xs == 0) && bit else bit

theorem policy_early (P : Suite) (h : Nat) (C : Plan m q B W) (Y : Fin t → Trace m) :
    policy true P h C Y = Closure.learn P h C Y := rfl

variable (early : Bool) (P : Suite) (h : Nat) (U : Code C) (T : Cache m q B)
    {Y : Fin t → Trace m} (ok : T = (data C Y).train)

def install : Routine (policy early P h C Y) where
  slice := Slicer.through
  use := Compile.unrestricted m
  initial i u _ := ⟨T.initial[i.val][u.val],4⟩
  read i s _ _ xs :=
    let w := U.field.run s xs
    let hit := lookup T i s w.value
    let take := decideRow early xs hit.value
    ⟨take.value,w.steps+hit.steps+take.steps+5⟩
  initial_value i a _ := by rw [ok]; rfl
  read_value i s _ _ xs := by
    simp only [ok,decideRow_value,lookup_value,U.field.value,policy]

def onlineCost (q t W p : Nat) :=
  Slicer.price q+p+readPrice t W+(5*(q+1)+5)+5

theorem install_within (fast : U.Within p) (cap : onlineCost q t W p ≤ u) :
    (install early P h U T ok).Within u where
  slice s xs len views := (Slicer.through_within s xs len views).trans
    (le_trans (by unfold onlineCost; omega) cap)
  use _ _ := (show 1 ≤ onlineCost q t W p by unfold onlineCost; omega).trans cap
  initial _ _ _ := (show 4 ≤ onlineCost q t W p by unfold onlineCost; omega).trans cap
  read i s _ _ xs len views := by
    subst T
    refine le_trans ?_ cap
    apply Nat.add_le_add_right _ 5
    apply Nat.add_le_add _ (decideRow_steps early xs _ len)
    apply Nat.add_le_add _ (lookup_steps (data C Y) i s _)
    exact (fast.field s xs len views).trans (Nat.le_add_left _ _)

theorem online_poly {q t W p : Nat → Nat} (pq : PolyBound q) (pt : PolyBound t)
    (pW : Short W) (pp : PolyBound p) :
    PolyBound (fun z ↦ onlineCost (q z) (t z) (W z) (p z)) :=
  let five := PolyBound.const 5
  let tally := (five.mul (pq.add (PolyBound.const 1))).add five
  ((((Slicer.price_poly pq).add pp).add (read_poly pt pW)).add tally).add five

variable (D : Tick (Code C)) (A : Tick (Fin t → Trace m)) (same : A.value = Y)

def emit : Tick (Routine (policy early P h C Y)) :=
  let trained := train D.value A.value
  let agree := (train_value D.value A.value).trans (congrArg (fun ys ↦ (data C ys).train) same)
  ⟨install early P h D.value trained.value agree,D.steps+A.steps+trained.steps+5⟩

def effort (m q t B W p b : Nat) :=
  p+b+(indexPrice m q t p+price m q t B W+3)+5+onlineCost q t W p

theorem emit_steps (load : D.steps ≤ p) (fast : D.value.Within p)
    (read : A.steps ≤ b) (len : TraceCode.Sized q A.value) :
    (emit early P h D A same).steps ≤ effort m q t B W p b :=
  (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add load read)
    (train_steps D.value fast len)) 5).trans (Nat.le_add_right _ _)

theorem emit_within (fast : D.value.Within p) (b : Nat) :
    (emit early P h D A same).value.Within (effort m q t B W p b) :=
  install_within early P h D.value _ ((train_value D.value A.value).trans
    (congrArg (fun ys ↦ (data C ys).train) same)) fast (Nat.le_add_left _ _)

theorem effort_poly {m q t B W p b : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pt : PolyBound t) (pB : PolyBound B) (pW : Short W) (pp : PolyBound p) (pb : PolyBound b) :
    PolyBound (fun z ↦ effort (m z) (q z) (t z) (B z) (W z) (p z) (b z)) :=
  let loop := ((index_poly pm pq pt pp).add (price_poly pm pq pt pB pW)).add (PolyBound.const 3)
  (((pp.add pb).add loop).add (PolyBound.const 5)).add (online_poly pq pt pW pp)

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure.Meter
