module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeWindows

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

namespace OriginalBudget

open Phase.Private.Window
variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Padded.Direct.Multiple (FlexTest RawTest)
variable {u : Many.Test m q}

def Includes (B : Policies.Rules m q) (u : Many.Test m q) :=
  ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃t : Transcript (User (m z))⦄, Timing.Actual t.dag t.log →
    ∀ ⦃i : Slot (q z)⦄, Screen.Accept k i.val t → missing B z k i t → u z k i t

theorem includes (closed : Closed B) (inc : Includes B u) :
    Transfer.Includes (checkAll pm pq closed) u := by
  intro z k pos cap t log bad
  rw [excluded] at bad
  obtain ⟨i,hit,no⟩ := bad
  exact ⟨i,hit,inc pos cap log hit no⟩

theorem reflexive (B : Policies.Rules m q) : Includes B (missing B) :=
  fun _ _ _ _ _ _ _ _ ↦ id

variable (pr : PolyBound r)

include room ok pr

theorem flex_iff (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (closed : Closed B) (fast : FlexFast T) :
    UniformSmall (flexKI S hh T) ↔
      WindowSmall q (Many.flexGap hh S T (Many.someSlot (missing B))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have same := flex_close (hh := hh) pm pq room ok sec closed pr fast
  rw [Phase.Private.flex_eq,same.iff_small,window_iff]

theorem flex_ki (sec : WithRegistration S q reveal (B.flex (Spot.always m q) pm pq S))
    (closed : Closed B) (inc : Includes B u) :
    Binary.Universal.TaggedKI hh S m q r ↔ FlexTest hh S u r := by
  refine ⟨Padded.Direct.Multiple.flex_necessary,?_⟩
  intro pass σ T fast
  have same := flex_close (hh := hh) pm pq room ok sec closed pr fast
  rw [← excluded pm pq closed] at same
  obtain ⟨w,ε,small,yes,low⟩ := Transfer.flex_windows pq (includes pm pq closed inc) same
  exact ⟨_,small.add (pass _ w (FinalTests.flex_fast pq fast _ w.pos) yes),low⟩

theorem raw_iff (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (closed : Closed B) (fast : RawFast q A) :
    UniformSmall (rawKI S hh A q) ↔
      WindowSmall q (Many.rawGap hh S A q (Many.someSlot (missing B))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have same := raw_close (hh := hh) pm pq room ok sec out closed pr fast
  rw [Phase.Private.raw_eq,same.iff_small,window_iff]

theorem raw_ki (sec : WithRegistration S q reveal (B.raw (Spot.always m q) pm pq S))
    (out : ∀ J : RawCase P bits m q, RandomBits.Unary.Root S.S S.T q S.e
      (B.root (Spot.always m q) pm pq S J))
    (closed : Closed B) (inc : Includes B u) :
    Binary.Universal.PlainKI hh S m q r ↔ RawTest hh S u r := by
  refine ⟨Padded.Direct.Multiple.raw_necessary,?_⟩
  intro pass σ A fast
  have same := raw_close (hh := hh) pm pq room ok sec out closed pr fast
  rw [← excluded pm pq closed] at same
  obtain ⟨w,ε,small,yes,low⟩ := Transfer.raw_windows pq (includes pm pq closed inc) same
  exact ⟨_,small.add (pass _ w (FinalTests.raw_fast pq fast _ w.pos) yes),low⟩

end OriginalBudget

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
