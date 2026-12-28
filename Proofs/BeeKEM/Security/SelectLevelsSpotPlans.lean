module

public import Proofs.BeeKEM.Security.SelectLevelsSpotTest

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

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

variable (pq : PolyBound q) (C : References m q) (u : Test m q) (d : Target.Selectors m q)
    (on : Bool)

noncomputable def plans : Plans m q (fun z ↦ (EditBudget.fixed pq 0).count C z + 1) :=
  fun z k ↦ ((EditBudget.fixed pq 0).book C z k).switched (Varying.positive q z)
    k 0 (d z).2.2.1 (u.run z k) on

noncomputable def code : Classifiers (plans pq C u d on) :=
  fun z k ↦ ((EditBudget.fixed pq 0).book C z k).switchCode (Varying.positive q z)
    k 0 (d z).2.2.1 (u.run z k) on

theorem cheap (pm : PolyBound m) : Cheap (code pq C u d on) := by
  obtain ⟨v,pv,ok⟩ := u.cheap
  have pn := Wide.Correct.count_poly pm pq (poly_height pq)
  have pc := (EditBudget.fixed pq 0).count_poly C pm pq
  refine ⟨_,(pv.add ((Deck.fee_poly pq pn pc).add (PolyBound.const 4))).add
    (PolyBound.const 3),fun z k pos ↦ ?_⟩
  exact ((EditBudget.fixed pq 0).book C z k).switch_within (Varying.positive q z)
    k 0 (d z).2.2.1 (u.run z k) on (ok z k pos)

theorem deep : Deep (plans pq C u d on) (height q) d :=
  fun z k _ _ ↦ ((EditBudget.fixed pq 0).book C z k).switched_deep (Varying.positive q z)
    k 0 (d z).2.2.1 (u.run z k) on

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
