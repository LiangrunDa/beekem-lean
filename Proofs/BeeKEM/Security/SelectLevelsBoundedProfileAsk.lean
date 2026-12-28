module

public import Proofs.BeeKEM.Security.SelectLevelsBoundedProfileDeep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains required Feasible)
open Neighborhood (Coord value)

variable {E : Evidence m q h} {B M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h} {x : User m} {a : Coord m q}

open Grow (Reads)
open Select.Meter.Log (testAll testAll_steps testAll_value testBound test_poly)
variable {F : Grow.Checks m q}

def within (B M : Profile m q) : Tick Bool :=
  let ini := testAll (m+1) (fun x ↦ ⟨decide (M.initial x = true → B.initial x = true),5⟩)
  let row := testAll (q+1) (fun j ↦ ⟨decide (M.keep j ≤ B.keep j),3⟩)
  ini.both row

theorem within_iff : (within B M).value = true ↔ Contains B M := by
  simp only [within,Tick.both_true,testAll_value,List.all_eq_true,List.mem_finRange,
    true_implies,decide_eq_true_eq,TracePlan.Contains]

def check (F : Grow.Checks m q) (B : Profile m q) : Grow.Checks m q :=
  fun M ↦ (F M).both (within B M)

theorem reads_check (ok : Reads E F) (B : Profile m q) :
    Reads (restrict E B) (check F B) := by
  intro M
  rw [check,Tick.both_true,ok,within_iff,valid_iff]

def ask (F : Grow.Checks m q) (h : Nat) (i : Slot q) (B : Profile m q) : Tick Bool :=
  let opt := Grow.fill (check F B) h (q+1)
  ⟨decide (opt.value.keep i = h), opt.steps+3⟩

theorem ask_iff (ok : Reads E F) (i : Slot q) (B : Profile m q) :
    (ask F h i B).value = true ↔ (restrict E B).optimal.keep i = h := by
  simp only [ask,Grow.fill_value (reads_check ok B),decide_eq_true_eq,Evidence.optimal]

theorem ask_log (hh : 0 < h) (ok : Reads (Evidence.byLog q h k t) F)
    (i : Slot q) (B : Profile m q) :
    (ask F h i B).value = true ↔ (Evidence.byLog q h k t).optimal.keep i = h ∧
      Contains B (required hh i t) :=
  (ask_iff ok i B).trans (deep_iff hh)

def checkFee (m q u : Nat) := u + (testBound (m+1) 5 + testBound (q+1) 3 + 1) + 1

def askFee (m q h u : Nat) := Grow.fillFee m q h (checkFee m q u) (q+1) + 3

theorem check_steps (small : ∀ M, (F M).steps ≤ u) (B M : Profile m q) :
    (check F B M).steps ≤ checkFee m q u := by
  unfold check within Tick.both checkFee
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add (small _)
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add <;> apply testAll_steps <;> exact fun _ ↦ le_rfl

theorem ask_steps (small : ∀ M, (F M).steps ≤ u) (h : Nat) (i : Slot q) (B : Profile m q) :
    (ask F h i B).steps ≤ askFee m q h u :=
  Nat.add_le_add_right (Grow.fill_steps (check_steps small B) _ _) _

theorem ask_poly {m q h u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) : PolyBound (fun z ↦ askFee (m z) (q z) (h z) (u z)) :=
  let one := PolyBound.const 1
  let a := test_poly (pm.add one) (PolyBound.const 5)
  let b := test_poly (pq.add one) (PolyBound.const 3)
  let pc := (pu.add ((a.add b).add one)).add one
  (Grow.fill_poly pm pq ph pc (pq.add one)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.BoundedProfile
