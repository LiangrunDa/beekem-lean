module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDrawLibrary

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

open Storage.Sampling (dense order errors_eq mem_success)

variable {z k u : Nat} {d : Target.Selectors m q} {t : Transcript (User (m z))}
    {D : Trials m q} {e : PublicEvent m} {R : Nat → Nat}

abbrev Demands (m q : Nat → Nat) := Target.Selectors m q → Nat → PublicEvent m

def Listed (p : Demands m q) :=
  ∃ B : Library m q, ∀ d u z k t, k ≤ q z+2 → p d u z k t →
    ∃ j, Near d u z k (B.entry z j) t

def Likely (p : Demands m q) :=
  ∃ (D : Trials m q) (L : Nat → Nat), PolyBound L ∧
    ∀ d u z k t, k ≤ q z+2 → p d u z k t → D.Frequent d (L z) u z k t

def enumerated (B : Library m q) : Trials m q where
  seeds _ _ := Unit
  finite _ _ := inferInstance
  live _ _ := inferInstance
  width := B.size
  poly := B.poly
  table z _ _ := B.entry z

theorem enumerated_iff (B : Library m q) :
    (enumerated B).Frequent d 1 u z k t ↔ ∃ j, Near d u z k (B.entry z j) t := by
  change Fintype.card Unit ≤ 1 * (chances d u z k (fun _ : Unit ↦ B.entry z) t).card ↔ _
  rw [Fintype.card_unit,one_mul,Nat.succ_le_iff,Finset.card_pos]
  exact ⟨fun ⟨_,ok⟩ ↦ chances_iff.mp ok,fun yes ↦ ⟨(),chances_iff.mpr yes⟩⟩

theorem listed_iff (pm : PolyBound m) (pq : PolyBound q) (p : Demands m q) :
    Listed p ↔ Likely p := by
  constructor
  · rintro ⟨B,hit⟩
    exact ⟨enumerated B,fun _ ↦ 1,PolyBound.const 1,fun d u z k t cap yes ↦
      (enumerated_iff B).mpr (hit d u z k t cap yes)⟩
  rintro ⟨E,_,pL,hit⟩
  exact ⟨E.library pm pq pL,fun d u z k t cap yes ↦
    E.covers pm pq pL cap (hit d u z k t cap yes)⟩

end Limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
