module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignTotal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

open Family.Spot (Additive)
open Storage.Many (All)
variable {F : Event m → ℝ} {τ : ℝ} {sgn : Bool}

def select (B : Fin N → Table m q) (k : Nat) (i : Slot q) (C : Mask m q) : Event m :=
  fun t ↦ initial B k i t ∧ Allow C k t

def Positive (F : Event m → ℝ) (sgn : Bool) (N k : Nat) (i : Slot q) (τ : ℝ) (p : Event m) :=
  ∃ (B : Fin N → Table m q) (C : Mask m q),
    (∀ t, select B k i C t → p t) ∧ τ < oriented sgn F (select B k i C)

theorem positive_up : Upward (Positive F sgn N k i τ) := by
  rintro p r inc ⟨B,C,sub,h⟩
  exact ⟨B,C,fun _ yes ↦ inc _ (sub _ yes),h⟩

theorem positive_live (add : Additive F) (nn : 0 ≤ τ) (yes : Positive F sgn N k i τ p) :
    nonempty p := by
  obtain ⟨B,C,sub,big⟩ := yes
  by_contra no
  have eq : select B k i C = fun _ ↦ False := by
    funext t
    exact propext ⟨fun h ↦ no ⟨t,sub t h⟩,False.elim⟩
  rw [eq,(oriented_add add sgn).1] at big
  exact nn.not_gt big

theorem positive_empty (add : Additive F) (nn : 0 ≤ τ) :
    ¬Positive F sgn N k i τ (fun _ ↦ False) :=
  fun yes ↦ (positive_live add nn yes).elim fun _ ↦ id

theorem first_sum {B : Fin N → Table m q} {A : Word m q d → ArrayAt m q}
    {e : Word m q d → Event m} (add : Additive F)
    (small : Small q k (Positive F sgn N k i τ) p e)
    (inc : Includes (focus i) k R p A e)
    (sub : ∀ t, initial B k i t → p t ∧ ¬ ∃ w, covers (focus i) k R (A w) t) :
    oriented sgn F (initial B k i) ≤ length m q d * τ := by
  let g := fun w t ↦ initial B k i t ∧ e w t
  have one : Unique g := fun _ _ _ h j ↦ small.unique _ _ _ h.2 j.2
  refine total (oriented_add add sgn) one (fun t ↦ ⟨fun h ↦ ?_,fun ⟨_,yes⟩ ↦ yes.1⟩) ?_
  · obtain ⟨w,yes⟩ := inc t (sub t h).1 (sub t h).2
    exact ⟨w,h,yes⟩
  intro w
  obtain ⟨C,eq⟩ := small.box w
  have same : g w = select B k i C := by
    funext t
    exact propext (and_congr_right fun _ ↦ eq t)
  rw [same]
  exact not_lt.mp fun large ↦ small.low w
    ⟨B,C,fun t hit ↦ ⟨(sub t hit.1).1,(eq t).mpr hit.2⟩,large⟩

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
