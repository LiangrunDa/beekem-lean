module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeTests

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

variable (pm : PolyBound m) (pq : PolyBound q)
    (B : Nat → Rules m q) (D : Nat → Source m q)

structure Hard (d : Target.Selectors m q) (R : Nat → Nat) (z k : Nat)
    (t : Transcript (User (m z))) : Prop where
  eligible : Reach.event d z k t
  full : Cuts.Full (Varying.positive q z) k (d z).2.2.1 t
  high : R z < price (Varying.positive q z) k (d z).2.2.1 t
  edits : ∀ j ≤ R z, ∀ a, R z <
    expense ((B j).entry z k a) (Varying.positive q z) k (d z).2.2.1 t
  low : ∀ j ≤ R z, (z^(R z)+1) * (hits (D j) d (R z) z k t).card <
    Fintype.card ((D j).samples z k)

def Core (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  Scattered W d p ∧ ∃ R, Growing R ∧ ∀ z k t, p z k t → Hard B D d R z k t

theorem hard_of (eligible : Reach.event d z k t) (no : ¬tests pm pq B D d R z k t) :
    Hard B D d R z k t := by
  obtain ⟨pos,_,run,ok,hit⟩ := id eligible
  have full := of_not_not fun h ↦ ok ((Threshold.overdue_iff d pos run).mpr ⟨hit,h⟩)
  refine ⟨⟨pos,eligible.2⟩,full,?_,?_,?_⟩
  · exact lt_of_not_ge fun le ↦ no ⟨0,Nat.zero_le _,.inl
      ((RunMenu.covers_iff pm pq _ d run hit).mpr ⟨full,le⟩)⟩
  · exact fun j hj a ↦ lt_of_not_ge fun le ↦ no ⟨j,hj,.inr (.inl
      ((EditMenu.covers_iff pm pq (B j) _ d run hit).mpr ⟨full,a,le⟩))⟩
  exact fun j hj ↦ lt_of_not_ge fun le ↦ no ⟨j,hj,.inr (.inr ⟨eligible,le⟩)⟩

include pm pq in
theorem core (yes : Scattered W d p) :
    ∃ u, UniformSmall (mass q W (intersection p u)) ∧ Core B D W d (smaller p u) := by
  obtain ⟨R,grow,tiny⟩ := thin pm pq B D yes
  exact ⟨_,tiny,restrict yes (fun _ _ _ h ↦ h.1),R,grow,fun z k t h ↦
    hard_of pm pq B D (yes.1 z k t h.1) h.2⟩

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
