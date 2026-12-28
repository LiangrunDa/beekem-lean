module

public import Proofs.BeeKEM.Security.SelectLevelsBalanceAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

open Cost (ViewBound)

def Fits (u : Spot.Test m q) (z k budget : Nat) :=
  ∀ t : Transcript (User (m z)), t.log.length ≤ q z+1 → ViewBound t.log (q z+1) →
    (u.run z k t).steps ≤ budget

variable {F : Spot.Score m} {p : PublicEvent m} {a b : Nat}

theorem Fits.mono (ok : Fits u z k a) (le : a ≤ b) : Fits u z k b :=
  fun t len views ↦ (ok t len views).trans le

def OnBudget (F : Spot.Score m) (p : PublicEvent m) (q : Nat → Nat)
    (a z : Nat) :=
  ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ u : Spot.Test m q, Fits u z k (z^a) →
    (z : ℝ≥0∞)^a * ENNReal.ofReal |F z k (portion p u z k)| ≤ 1

theorem OnBudget.mono (ok : OnBudget F p q a z) (pos : 1 ≤ z) (le : b ≤ a) :
    OnBudget F p q b z := by
  intro k hk cap u fits
  have power : (z : ℝ≥0∞)^b ≤ (z : ℝ≥0∞)^a := pow_le_pow_right₀ (by exact_mod_cast pos) le
  exact (mul_le_mul_left power _).trans (ok k hk cap u (fits.mono (Nat.pow_le_pow_right pos le)))

theorem Balanced.uniform (ok : Balanced q F p) (a : Nat) :
    ∃ l, ∀ z ≥ l, OnBudget F p q a z := by
  classical
  let bad := fun z k (u : Spot.Test m q) ↦
    Fits u z k (z^a) ∧ ¬ (z : ℝ≥0∞)^a * ENNReal.ofReal |F z k (portion p u z k)| ≤ 1
  let pick := fun z k ↦ if hit : ∃ u, bad z k u then Classical.choose hit else Spot.always m q
  have cap (z k : Nat) : Fits (pick z k) z k (z^a + 1) := by
    unfold pick
    split
    next yes => exact (Classical.choose_spec yes).1.mono (Nat.le_succ _)
    exact fun _ _ _ ↦ Nat.le_add_left _ _
  have poly : PolyBound (fun z ↦ z^a) := ⟨a,0,fun _ _ ↦ le_rfl⟩
  let all : Spot.Test m q :=
    ⟨fun z k ↦ (pick z k).run z k,_,poly.add (PolyBound.const 1),fun z k _ ↦ cap z k⟩
  obtain ⟨l,le⟩ := ((window_iff _ _).mpr (ok all)).accuracy a
  refine ⟨l,fun z hz k pos limit u fit ↦ ?_⟩
  have pass : (z : ℝ≥0∞)^a * ENNReal.ofReal |F z k (portion p (pick z k) z k)| ≤ 1 := by
    have eq : clipped q z k = k := min_eq_left limit
    have localEq : portion p all z k = portion p (pick z k) z k := rfl
    simpa only [magnitude,eq,localEq] using le z hz k pos
  by_contra failed
  have hit : ∃ v, bad z k v := ⟨u,fit,failed⟩
  rw [show pick z k = Classical.choose hit from dite_eq_left hit] at pass
  exact (Classical.choose_spec hit).2 pass

theorem balanced_of_uniform (ok : ∀ a, ∃ l, ∀ z ≥ l, OnBudget F p q a z) :
    Balanced q F p := by
  intro u
  obtain ⟨cost,⟨b,start,fee⟩,le⟩ := u.cheap
  apply (window_iff _ _).mp
  apply UniformSmall.iff_accuracy.mpr
  intro a
  obtain ⟨l,pass⟩ := ok (max a b)
  refine ⟨max l (max start 1),fun z hz k pos ↦ ?_⟩
  obtain ⟨late,s⟩ := max_le_iff.mp hz
  obtain ⟨big,one⟩ := max_le_iff.mp s
  have power : (z : ℝ≥0∞)^a ≤ (z : ℝ≥0∞)^(max a b) :=
    pow_le_pow_right₀ (by exact_mod_cast one) (le_max_left ..)
  have fits : Fits u z (clipped q z k) (cost z) := le z _ (clipped_pos q z pos)
  exact (mul_le_mul_left power _).trans (pass z late _ (clipped_pos q z pos) (clipped_le q z k)
    u (fits.mono ((fee z big).trans (Nat.pow_le_pow_right one (le_max_right ..)))))

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
