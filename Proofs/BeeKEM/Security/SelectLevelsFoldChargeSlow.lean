module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargePrice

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

def any (u : Nat → Nat → PublicEvent m) (a : Nat) : PublicEvent m := fun z k t ↦
  ∃ j ≤ a, u a j z k t

theorem simultaneous (u : Nat → Nat → PublicEvent m)
    (each : ∀ a j, UniformSmall (mass q W (intersection p (u a j)))) :
    ∃ R, Growing R ∧ UniformSmall
      (mass q W (intersection p fun z k t ↦ any u (R z) z k t)) := by
  have fixed (a : Nat) : UniformSmall (mass q W (intersection p (any u a))) := by
    let f := fun j ↦ mass q W (intersection p (u a j))
    refine (small_sum (f := f) (a+1) (fun j _ ↦ each a j)).mono fun z k _ ↦ ?_
    let l := clipped q z k
    refine le_trans ?_ ((W z l).exists_le (fun j ↦ intersection p (u a j) z l) (Finset.range (a+1)))
    refine (W z l).mono ?_
    rintro y ⟨yes,j,le,ok⟩
    exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le le),yes,ok⟩
  exact slow_limit (fun a ↦ mass q W (intersection p (any u a))) fixed

theorem restrict (yes : Scattered W d p) (sub : ∀ z k t, v z k t → p z k t) :
    Scattered W d v := by
  refine ⟨fun z k t h ↦ yes.1 z k t (sub z k t h),fun D a L pl ↦ ?_⟩
  exact (yes.2 D a L pl).mono
    (mass_mono fun z k _ _ t h ↦ ⟨sub z k t h.1,h.2⟩)

def smaller (p u : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ ¬u z k t

theorem partition (p u : PublicEvent m) (F : Spot.Score m)
    (add : ∀ z k, Spot.Additive (F z k)) (z k) :
    F z k (p z k) = F z k (smaller p u z k) + F z k (intersection p u z k) := by
  have eq : p z k = fun t ↦ smaller p u z k t ∨ intersection p u z k t := by
    funext y
    apply propext
    unfold smaller intersection
    tauto
  conv_lhs => rw [eq]
  exact (add z k).2 _ _ fun _ a b ↦ b.2 a.2

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
