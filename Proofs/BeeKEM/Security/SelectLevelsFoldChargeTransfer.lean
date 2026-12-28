module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable {W : Law m} {d : Target.Selectors m q} {p v : PublicEvent m}
    {R : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

variable {B : Nat → Rules m q} {D : Nat → Source m q}

theorem transfer (yes : Core B D W d p) {c : Nat}
    (cap : ∀ z k t, p z k t → (exposed t).card ≤ c)
    (F : Spot.Score m) (add : ∀ z k, Spot.Additive (F z k))
    {x y : Amount} (close : Residual.Close x (fun z k ↦
      y z (clipped q z k) + F z (clipped q z k) (p z (clipped q z k))))
    (late : WindowSmall q y) (test : Narrow d (magnitude x)) :
    UniformSmall (magnitude x) := by
  obtain ⟨U,grow,sub⟩ := yes.support cap
  let r : Amount := fun z k ↦
    if U z * (k+1) ≤ (d z).2.2.1.val then x z k else y z (clipped q z k)
  have tiny : UniformSmall (magnitude r) := by
    refine ((test U grow).add ((window_iff q _).mpr late)).mono fun z k _ ↦ ?_
    simp only [r,magnitude]
    split
    · exact le_add_of_nonneg_right bot_le
    exact le_add_of_nonneg_left bot_le
  suffices h : Residual.Close x r from h.transfer tiny
  unfold Residual.Close at close ⊢
  refine close.mono fun z k _ ↦ ?_
  simp only [magnitude,r]
  split
  · simp
  rename_i h
  have empty : p z (clipped q z k) = fun _ ↦ False :=
    funext fun t ↦ propext (iff_false_intro fun mem ↦ h (sub z k t mem))
  rw [empty,(add _ _).1,add_zero]

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
