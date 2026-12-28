module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareWallet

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

variable (pm : PolyBound m) (pq : PolyBound q)

def condition : Transfer.Condition m q :=
  Transfer.each pq (CountTests.condition pm pq (CountTests.table m q (CountTests.limit q)))

theorem excluded : Transfer.excluded (condition pm pq) = conflict m q := by
  let D := CountTests.condition pm pq (CountTests.table m q (CountTests.limit q))
  have eq : Transfer.excluded D = Many.someSlot (CountTests.denied m q) := by
    rw [CountTests.excluded,CountTests.failure_eq,CountTests.short_eq]
  funext z k t
  apply propext
  change Game.Accept k true t ∧
    ¬ (∀ p : Slot (q z), (D.rule z k).holds (record p.val t)) ↔ _
  rw [not_forall]
  constructor
  · rintro ⟨ok,p,bad⟩
    have sim := Survives.Position.follows p.val t
    have no : Transfer.excluded D z k (record p.val t) :=
      ⟨⟨Phase.weaken sim.edits ok.1,rfl⟩,bad⟩
    rw [eq] at no
    obtain ⟨i,yes,denied⟩ := no
    exact ⟨p,ok,i,yes.2,denied⟩
  rintro ⟨p,hit,i,ask,denied⟩
  have sim := Survives.Position.follows p.val t
  have no : Many.someSlot (CountTests.denied m q) z k (record p.val t) :=
    ⟨i,⟨⟨Phase.weaken sim.edits hit.1,rfl⟩,ask⟩,denied⟩
  rw [← eq] at no
  exact ⟨hit,p,no.2⟩

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
