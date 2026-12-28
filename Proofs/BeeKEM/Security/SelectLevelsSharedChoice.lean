module

public import Proofs.BeeKEM.Security.SelectLevelsSharedThreshold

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

namespace Sharing

open Attention (Law mass eligible serves noEdit)
open SharedRows (Template Accepts)

structure Labels (m : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  key : ∀ z, Nat → Transcript (User (m z)) → Fin (size z)

abbrev Guide (B : Labels m) (q : Nat → Nat) :=
  ∀ z, Nat → Fin (B.size z) → Template (m z) (q z)

def conflict (d : Target.Selectors m q) (p : PublicEvent m) (B : Labels m) (z k : Nat) :=
  SharedRows.pair (Varying.positive q z) k (d z).2.2.1 (p z k) (B.key z k)

noncomputable def pressure (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (B : Labels m) (z k : Nat) :=
  Couple.pressure (W z k) (conflict d p B z k)

def loss (d : Target.Selectors m q) (p : PublicEvent m) (B : Labels m)
    (C : Guide B q) : PublicEvent m :=
  fun z k ↦ SharedRows.miss (Varying.positive q z) k (d z).2.2.1 (p z k) (B.key z k) (C z k)

def Thin (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (B : Labels m) :=
  UniformSmall (fun z k ↦ pressure W d p B z (clipped q z k))

theorem select (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (B : Labels m) :
    ∃ C : Guide B q, ∀ z k, (W z k).value (loss d p B C z k) ≤
      ((B.size z * SharedRows.width (m z) (q z) : Nat) : ℝ≥0∞) * threshold z (pressure W d p B z k) := by
  choose C use using fun z k ↦ SharedRows.cover
    (Couple.intrinsic (W z k) (conflict d p B z k)) (tiny z (Couple.pressure_cap _ _))
  refine ⟨C,fun z k ↦ ?_⟩
  simpa only [Fintype.card_fin,loss,pressure] using use z k

noncomputable def chosen (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (B : Labels m) :
    Guide B q := (select W d p B).choose

variable {d : Target.Selectors m q} {p r : PublicEvent m} {B : Labels m}
    {W : Law m} {C : Guide B q} {z k : Nat}

theorem Thin.loss_small (pm : PolyBound m) (pq : PolyBound q) (ok : Thin W d p B) :
    UniformSmall (mass q W (loss d p B (chosen W d p B))) :=
  ((threshold_small ok).mul_poly (B.poly.mul (width_poly pm pq))).mono fun z k _ ↦
    (select W d p B).choose_spec z (clipped q z k)

theorem thin_of_loss (ok : UniformSmall (mass q W (loss d p B C))) : Thin W d p B := by
  refine (ok.add ok).mono fun z k _ ↦ ?_
  rw [← two_mul]
  exact SharedRows.pressure_le (C z (clipped q z k))

theorem thin_iff (pm : PolyBound m) (pq : PolyBound q) :
    Thin W d p B ↔ ∃ C : Guide B q, UniformSmall (mass q W (loss d p B C)) :=
  ⟨fun ok ↦ ⟨_,ok.loss_small pm pq⟩,fun ⟨_,ok⟩ ↦ thin_of_loss ok⟩

end Sharing

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
