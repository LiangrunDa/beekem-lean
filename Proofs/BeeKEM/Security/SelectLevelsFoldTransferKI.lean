module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferWindows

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

variable {u : Many.Test m q}

def FlexTest (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) (r : Nat → Nat) :=
  ∀ {σ : Nat → Type} (T : Tagged P bits m q σ r) (w : Schedule q),
    FlexFast T → Many.Isolated.FlexYes hh S w u T →
    Negligible fun z ↦ magnitude (Many.flexGap hh S T (vote m)) z (w.win z)

theorem flex_necessary (all : Binary.Universal.TaggedKI hh S m q r) :
    FlexTest hh S u r := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro σ T w fast yes
  have low := (all T fast).schedule w.win w.pos
  refine low.mono fun z ↦ ?_
  rw [Phase.Private.flex_eq,magnitude,magnitude,yes.rate]

include room ok in
theorem flex_ki (pr : PolyBound r) (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (cover : Includes D u) :
    Binary.Universal.TaggedKI hh S m q r ↔ FlexTest hh S u r := by
  refine ⟨flex_necessary,?_⟩
  intro pass σ T fast
  obtain ⟨w,ε,small,yes,low⟩ := flex_windows (hh := hh) pm pq room ok pr sec cover fast
  exact ⟨_,small.add (pass _ w (FinalTests.flex_fast pq fast _ w.pos) yes),low⟩

def RawTest (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) (r : Nat → Nat) :=
  ∀ {σ : Nat → Type} (A : Phase.Private.Original P bits m σ r) (w : Schedule q),
    RawFast q A → Many.Isolated.RawYes hh S w u A →
    Negligible fun z ↦ magnitude (Many.rawGap hh S A q (vote m)) z (w.win z)

theorem raw_necessary (all : Binary.Universal.PlainKI hh S m q r) :
    RawTest hh S u r := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro σ A w fast yes
  have low := (all A fast).schedule w.win w.pos
  refine low.mono fun z ↦ ?_
  rw [Phase.Private.raw_eq,magnitude,magnitude,yes.rate]

include room ok in
theorem raw_ki (pr : PolyBound r) (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (cover : Includes D u) :
    Binary.Universal.PlainKI hh S m q r ↔ RawTest hh S u r := by
  refine ⟨raw_necessary,?_⟩
  intro pass σ A fast
  obtain ⟨w,ε,small,yes,low⟩ := raw_windows (hh := hh) pm pq room ok pr sec out cover fast
  exact ⟨_,small.add (pass _ w (FinalTests.raw_fast pq fast _ w.pos) yes),low⟩

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
