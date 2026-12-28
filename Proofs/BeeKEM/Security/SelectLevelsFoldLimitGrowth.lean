module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLimitPrinciple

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

theorem tail_delete (W : Law m) (d : Target.Selectors m q) (pq : PolyBound q)
    (grow : Growing R) (pL : PolyBound L) (r : Nat) :
    ∃ l, ∀ z ≥ l, ∀ k t, Timing.Actual t.dag t.log → tail W d pq R z k t →
      let i := (d z).2.2.1
      r < (Storage.payers k i t).card ∧ r < (Storage.keepers i t).card ∧
      ∀ s : Finset (User (m z)), s.card ≤ r →
        L z < Storage.afterFee s k i t ∧
          (Storage.payers k i t ∩ Storage.keepers i t ⊆ s →
            L z < Separator.fee (Storage.payers k i t \ s) (Storage.keepers i t \ s)) := by
  obtain ⟨a,u,cap⟩ := pL
  obtain ⟨v,rise⟩ := grow.2.2 (max r a)
  refine ⟨max 1 (max u v),fun z hz k t log yes ↦ ?_⟩
  have up := rise z (by omega)
  have step : L z ≤ z^(R z) := (cap z (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have pos : 0 < z^(R z) := pow_pos (by omega) _
  obtain ⟨first,second⟩ := yes.2.2.many pos
  refine ⟨lt_of_le_of_lt (by omega) first,lt_of_le_of_lt (by omega) second,fun s few ↦ ?_⟩
  obtain ⟨one,two⟩ := apart_delete yes.2 pos log s (by omega)
  exact ⟨step.trans_lt one,fun both ↦ step.trans_lt (two both)⟩

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
