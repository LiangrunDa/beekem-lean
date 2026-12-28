module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredLocal
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredChangesFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Blend

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Peel.Product (Odds Rules Compatible Panel Heavy mass play denom product)

variable {m q W n k B C d : Nat} {F : Feature m q W} {pool : Set (Trace m)}
    {R T : Trace m → Prop} {D E : Peel.Action m}

def count (a x : Peel.Active n) := Peel.size fun i ↦ a i && x i

def pick (a x y : Peel.Active n) : Peel.Active n :=
  if count a x ≤ count a y then y else x

def mix (D E : Peel.Action m) : Peel.Action m :=
  fun n Y a ↦ pick a (D n Y a) (E n Y a)

theorem count_pick (a x y : Peel.Active n) :
    count a (pick a x y) = max (count a x) (count a y) := by
  unfold pick
  split
  · exact (max_eq_right (by assumption)).symm
  exact (max_eq_left (le_of_not_ge (by assumption))).symm

structure Candidate (F : Feature m q W) (k B : Nat) (pool : Set (Trace m))
    (R : Trace m → Prop) (D : Peel.Action m) : Prop where
  gain : ∀ n Y a x, Peel.On pool Y a → (∀ i, x i = true → a i = true ∧ R (Y i)) →
    Peel.size x ≤ B * count a (D n Y a)
  free : ∀ n Y a, Peel.On pool Y a → ∀ i j, Peel.chosen a (D n Y) i = true →
    Peel.chosen a (D n Y) j = true → edge F k (Y i) (Y j) = false

theorem Candidate.good (ok : Candidate F k B pool R D) (all : ∀ v ∈ pool, R v) :
    Peel.Good F k B pool D :=
  ⟨fun n Y a on ↦ ok.gain n Y a a on (fun i yes ↦ ⟨yes,all _ (on i yes)⟩),ok.free⟩

theorem Candidate.join (left : Candidate F k B pool R D) (right : Candidate F k C pool T E) :
    Candidate F k (B+C) pool (fun v ↦ R v ∨ T v) (mix D E) := by
  classical
  constructor
  · intro n Y a x on sub
    let split : Peel.Selector n := fun _ i ↦ decide (R (Y i))
    have l := left.gain n Y a (Peel.chosen x split) on (by
      intro i yes
      obtain ⟨mem,ok⟩ := (Bool.and_eq_true ..).mp yes
      exact ⟨(sub i mem).1,of_decide_eq_true ok⟩)
    have r := right.gain n Y a (Peel.leave x split) on (by
      intro i yes
      obtain ⟨mem,no⟩ := (Bool.and_eq_true ..).mp yes
      have nope : ¬R (Y i) := by simpa [split] using no
      exact ⟨(sub i mem).1,(sub i mem).2.resolve_left nope⟩)
    rw [← Peel.partition x split,mix,count_pick,Nat.add_mul]
    exact Nat.add_le_add (l.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (r.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  intro n Y a on i j
  simp only [Peel.chosen,mix,pick]
  split
  · exact right.free n Y a on i j
  exact left.free n Y a on i j

theorem good (left : Candidate F k B pool R D) (right : Candidate F k C pool T E)
    (all : ∀ v ∈ pool, R v ∨ T v) :
    Peel.Good F k (B+C) pool (mix D E) :=
  (left.join right).good all

section Product

variable (w : Odds d) (A : Panel n d) (xs : List (Fin d)) (a x : Peel.Active n)

theorem partial_gain
    (large : ∀ i, x i = true → a i = true ∧ denom w xs ≤ B * product w (A i) xs) :
    Peel.size x ≤ B * count a (play w A xs a) := by
  have eq : count a (play w A xs a) = Peel.size (play w A xs a) := by
    unfold count
    apply congrArg Peel.size
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    exact ⟨And.right,fun yes ↦ ⟨Peel.Product.survives w A xs a yes,yes⟩⟩
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ (Peel.Product.denom_pos w xs)
  have start : denom w xs * Peel.size x ≤ B * mass w A xs a := by
    rw [Peel.size,mass,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases yes : x i with
    | false => simp [Peel.bit]
    | true =>
      obtain ⟨active,hit⟩ := large i yes
      simpa [Peel.bit,active] using hit
  exact start.trans ((Nat.mul_le_mul_left B (Peel.Product.play_mass w A xs a)).trans_eq
    (by ac_rfl))

theorem of_product {f : Rules m d}
    (sound : Compatible F k pool f) (heavy : ∀ v ∈ pool, R v → Heavy w B (f v)) :
    Candidate F k B pool R (Peel.Product.action w f) := by
  constructor
  · intro n Y a x on sub
    apply partial_gain
    intro i active
    obtain ⟨mem,yes⟩ := sub i active
    exact ⟨mem,heavy _ (on i mem) yes⟩
  intro n Y a on i j li rj
  obtain ⟨hi,left⟩ := (Bool.and_eq_true ..).mp li
  obtain ⟨hj,right⟩ := (Bool.and_eq_true ..).mp rj
  exact sound _ (on i hi) _ (on j hj) (fun c ↦
    Peel.Product.both w (f ∘ Y) c (List.finRange d) a left right (List.mem_finRange _))

end Product

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Blend
