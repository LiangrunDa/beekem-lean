module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumLibrary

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

namespace Library

variable (B : Library m q) (pos : ∀ z k, 0 < B.count z k)
    (d : Target.Selectors m q) (R : Nat) (L : Nat → Nat)

def fit : PublicEvent m := fun z k t ↦
  Assignment.minimum (B.row z k) (Varying.positive q z) k (d z).2.2.1 t ≤ R ∧
    (B.count z k)^(m z+1) ≤ (L z+1) * Assignment.product (B.pattern d R z k t)

theorem fit_broad {z k : Nat} {t : Transcript (User (m z))}
    (ok : Reach.event d z k t) (pay : B.fit d R L z k t) :
    B.broad (B.uniform pos) d R L z k t :=
  ⟨ok,Assignment.density_of_product (pos z k) (Assignment.paid_iff.mpr pay.1) pay.2⟩

theorem narrow_iff (z k t) :
    B.narrow (B.uniform pos) d R L z k t ↔ Reach.event d z k t ∧
      (L z+1) * Assignment.volume (B.pattern d R z k t) < (B.count z k)^(m z+1) := by
  rw [narrow,uniform,Assignment.uniform_iff,not_le]

theorem narrow_not_fit {z k : Nat} {t : Transcript (User (m z))}
    (yes : B.narrow (B.uniform pos) d R L z k t) : ¬B.fit d R L z k t :=
  fun ok ↦ yes.2 (B.fit_broad pos d R L yes.1 ok).2

end Library

variable (pm : PolyBound m) (pq : PolyBound q) {W : Law m} {d : Target.Selectors m q}
    {p : PublicEvent m} (B : Library m q) (R : Nat) (pl : PolyBound L)

include pm pq pl in
theorem Scattered.broad (ok : Scattered W d p) (D : B.Prior) :
    UniformSmall (mass q W (intersection p (B.broad D d R L))) := by
  rw [← B.rich_eq pm pq D d R L]
  exact ok.2 _ _ _ pl

include pm pq pl in
theorem Scattered.fit (ok : Scattered W d p) (pos : ∀ z k, 0 < B.count z k) :
    UniformSmall (mass q W (intersection p (B.fit d R L))) := by
  refine (ok.broad pm pq B R pl (B.uniform pos)).mono (mass_mono ?_)
  exact fun z k _ _ t yes ↦ ⟨yes.1,B.fit_broad pos d R L (ok.1 z k t yes.1) yes.2⟩

def Balanced (W : Law m) (d : Target.Selectors m q) : Prop :=
  ∀ a, ∃ (B : Library m q) (R : Nat) (L : Nat → Nat), (∀ z k, 0 < B.count z k) ∧
    PolyBound L ∧ Accuracy a (mass q W (intersection (Reach.event d) (exceptFor (B.fit d R L))))

include pm pq in
theorem Balanced.adequate (ok : Balanced W d) : Adequate W d := by
  intro a
  obtain ⟨B,R,L,pos,pl,few⟩ := ok a
  refine ⟨B.pool pm pq (B.uniform pos),R,L,pl,?_⟩
  rw [B.rare_eq pm pq]
  exact few.mono (mass_mono fun z k _ _ _ yes ↦
    ⟨yes.1,B.narrow_not_fit pos d R L yes⟩)

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
