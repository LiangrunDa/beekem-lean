module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsRate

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_small (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (C : FlexCase P bits m q) (D : Library m q)
    (yes : ∀ w : Schedule q, Negligible (fun z ↦
      magnitude (flexEvent hh S (flex_case pm pq D w C) (vote m)) z (w.win z))) :
    UniformSmall (flexKI S hh C.player) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq]
  apply (flex_close pm pq room ok D C sec).transfer
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (flexEvent hh S C (missed D C.d)))
  refine ⟨_,yes w,fun z k pos ↦ ?_⟩
  rw [flex_rate pm pq D w C z]
  exact high z k pos

theorem flex_test (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (D : Library m q) :
    Target.FlexTest hh S m q ↔ FlexCheck hh S D := by
  refine ⟨flex_necessary D,?_⟩
  intro yes d σ A fast before
  let C : FlexCase P bits m q := ⟨σ,d,A,fast,before⟩
  exact flex_small pm pq room ok sec C D
    (fun w ↦ yes _ w (flex_guess pm pq D w C))

theorem raw_small (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (C : RawCase P bits m q) (D : Library m q)
    (yes : ∀ w : Schedule q, Negligible (fun z ↦
      magnitude (rawEvent hh S (raw_case pm pq D w C) (vote m)) z (w.win z))) :
    UniformSmall (rawKI S hh C.player q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq]
  apply (raw_close pm pq room ok D C sec out).transfer
  obtain ⟨w,high⟩ := Reads.peak q (magnitude (rawEvent hh S C (missed D C.d)))
  refine ⟨_,yes w,fun z k pos ↦ ?_⟩
  rw [raw_rate pm pq D w C z]
  exact high z k pos

theorem raw_test (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (D : Library m q) :
    Target.RawTest hh S m q ↔ RawCheck hh S D := by
  refine ⟨raw_necessary D,?_⟩
  intro yes d σ A fast before
  let C : RawCase P bits m q := ⟨σ,d,A,fast,before⟩
  exact raw_small pm pq room ok sec out C D
    (fun w ↦ yes _ w (raw_guess pm pq D w C))

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
