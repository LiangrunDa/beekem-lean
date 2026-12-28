module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestMiddle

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

namespace CountTests

open Phase.Private.Window
open Folded
open OperationTrace (middle)
open Native
open Cuts (Full price)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {u : Many.Test m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

abbrev Boards (m q : Nat → Nat) := ∀ z, Nat → Pricing.Board (m z) (q z)

variable {F : Boards m q}

def condition (pm : PolyBound m) (pq : PolyBound q) (F : Boards m q) : Transfer.Condition m q where
  rule z k := ⟨Pricing.All (F z k) (Varying.positive q z) k,fun sim yes ↦ Pricing.All.moves sim yes⟩
  test := ⟨fun z k ↦ Pricing.check (F z k) (Varying.positive q z) k,
    _,Pricing.fee_poly pm pq (poly_height pq),
    fun z k _ _ len views ↦ Pricing.check_steps (F z k) _ k _ len views⟩
  eval z k t := Pricing.checked (F z k) (Varying.positive q z) k t

def failure (F : Boards m q) : Many.Test m q := fun z k i t ↦
  Native.present (height q z) i t ∧ ¬ Pricing.Pass (F z k i) (Varying.positive q z) k i t

theorem excluded (pm : PolyBound m) (pq : PolyBound q) (F : Boards m q) :
    Transfer.excluded (condition pm pq F) = Many.someSlot (failure F) := by
  funext z k t
  apply propext
  change Game.Accept k true t ∧ ¬ Pricing.All (F z k) (Varying.positive q z) k t ↔ _
  simp only [Pricing.All,Many.someSlot,failure,Screen.Accept,not_forall]
  exact ⟨fun ⟨ok,i,mark,yes,no⟩ ↦ ⟨i,⟨ok,mark⟩,yes,no⟩,
    fun ⟨i,⟨ok,mark⟩,yes,no⟩ ↦ ⟨ok,i,mark,yes,no⟩⟩

def Bounded (F : Boards m q) (L : Nat → Nat) :=
  ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃t⦄, Replay.RealLog (q z) (Varying.positive q z) k t →
    ∀ ⦃i : Slot (q z)⦄, Screen.Accept k i.val t →
      Pricing.Pass (F z k i) (Varying.positive q z) k i t →
      price (Varying.positive q z) k i t ≤ L z

theorem restricted (pm : PolyBound m) (pq : PolyBound q) (cheap : Bounded F L)
    (d : Target.Selectors m q) :
    Transfer.Restricted (condition pm pq F) (Threshold.rest d L) := by
  intro z k pos cap t run bad
  rw [excluded]
  obtain ⟨hit,no⟩ := bad
  exact ⟨_,hit,Native.present_of_hit run hit,fun pass ↦
    no ⟨pass.1,cheap pos cap run hit pass⟩⟩

theorem includes (pm : PolyBound m) (pq : PolyBound q)
    (sub : ∀ z k i t, failure F z k i t → u z k i t) :
    Transfer.Includes (condition pm pq F) u := by
  intro z k _ _ t _ bad
  rw [excluded] at bad
  obtain ⟨i,hit,no⟩ := bad
  exact ⟨i,hit,sub z k i t no⟩

end CountTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
