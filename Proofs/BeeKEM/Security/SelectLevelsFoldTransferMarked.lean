module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferEvery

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

def checkAll (pm : PolyBound m) (pq : PolyBound q) (D : Library m q) : Transfer.Condition m q where
  rule z k := ⟨All (D.entry z) (height (expanded m q) z) k,fun sim yes ↦
    OperationTrace.Multiple.All.moves (Varying.positive _ _) sim yes⟩
  test := ⟨fun z k ↦ OperationTrace.Multiple.check (D.entry z) (height (expanded m q) z) k,
    _,OperationTrace.Multiple.fee_poly pm pq (poly_height (Forecast.poly pm pq)) D.poly,
    fun z k _ _ len views ↦ OperationTrace.Multiple.check_steps (D.entry z) _ k _ len views⟩
  eval z k t := OperationTrace.Multiple.checked (D.entry z) _ k t

def missed (D : Library m q) : PublicEvent m := fun z k t ↦
  ∃ i : Slot (q z), Screen.Accept k i.val t ∧
    ¬ ∃ a, OperationTrace.Works (D.entry z a) (height (expanded m q) z) k i t

theorem excluded (pm : PolyBound m) (pq : PolyBound q) (D : Library m q) :
    Transfer.excluded (checkAll pm pq D) = missed D := by
  funext z k t
  apply propext
  change Game.Accept k true t ∧ ¬ All (D.entry z) (height (expanded m q) z) k t ↔ _
  simp only [All,missed,Screen.Accept,not_forall]
  exact ⟨fun ⟨ok,i,mark,no⟩ ↦ ⟨i,⟨ok,mark⟩,no⟩,fun ⟨i,⟨ok,mark⟩,no⟩ ↦ ⟨ok,i,mark,no⟩⟩

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
