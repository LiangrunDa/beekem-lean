module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitStage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Limit

open Attention (Law mass mass_mono Compares SlowClose SlowSmall OftenSmall Slowly)
open Concentration (Weights miss)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {R : Nat → Nat} {a b z k : Nat}

variable {p : Transcript (User (m z)) → Prop} {n : Nat}

theorem Thin.list (low : Thin W d b z k p) {u : Nat} (le : u ≤ b)
    (B : Fin n → Storage.Table (m z) (q z)) :
    (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ p t ∧ ∃ j, Near d u z k (B j) t) ≤ n := by
  let f := fun j t ↦ p t ∧ Near d b z k (B j) t
  have inc : (W z k).value (fun t ↦ p t ∧ ∃ j, Near d u z k (B j) t) ≤
      (W z k).value (fun t ↦ ∃ j ∈ Finset.univ, f j t) := by
    refine (W z k).mono ?_
    rintro _ ⟨yes,j,hit⟩
    exact ⟨j,Finset.mem_univ _,yes,Nat.le_trans hit le⟩
  refine (mul_le_mul_right (inc.trans ((W z k).exists_le f Finset.univ)) _).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ low (B j))

variable {I : Type} [Fintype I] [Nonempty I]

noncomputable def chances (d : Target.Selectors m q) (u z k : Nat)
    (B : I → Fin n → Storage.Table (m z) (q z)) (t : Transcript (User (m z))) : Finset I :=
  Finset.univ.filter fun y ↦ ∃ j, (Storage.defects (B y j) k (d z).2.2.1 t).card ≤ u

omit [Nonempty I] in
theorem chances_iff {B : I → Fin n → Storage.Table (m z) (q z)}
    {u : Nat} {t : Transcript (User (m z))} {y : I} :
    y ∈ chances d u z k B t ↔ ∃ j, Near d u z k (B y j) t := by
  simp only [chances,Finset.mem_filter,Finset.mem_univ,true_and,Near]

theorem Thin.random (low : Thin W d b z k p) {u : Nat} (le : u ≤ b)
    (B : I → Fin n → Storage.Table (m z) (q z)) (r : Nat) :
    (z : ℝ≥0∞)^b * (W z k).value
      (fun t ↦ p t ∧ Fintype.card I ≤ r * (chances d u z k B t).card) ≤ ↑(r*n) := by
  let f := chances d u z k B
  let v := fun t ↦ p t ∧ Fintype.card I ≤ r * (f t).card
  obtain ⟨y,best⟩ := (W z k).frequent_choice v f (B := r) (fun _ h ↦ h.2)
  refine (mul_le_mul_right best _).trans ?_
  rw [mul_left_comm,Nat.cast_mul]
  refine mul_le_mul_right ?_ _
  refine le_trans ?_ (low.list le (B y))
  exact mul_le_mul_right ((W z k).mono fun _ h ↦ ⟨h.1.1,chances_iff.mp h.2⟩) _

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
