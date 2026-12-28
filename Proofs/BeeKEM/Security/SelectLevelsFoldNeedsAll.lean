module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsShort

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

open OperationTrace (Locked Heavy errors flip middle)
open Cutoff (FlexGuess RawGuess Enforces scored)
open FinalTests (both negate)

variable {t : Transcript (User (m z))} {D : Library m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem flex_heavy_ki (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (D : Library m q) (pL : PolyBound L) :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.TaggedKI hh S m q r) ↔
      FlexOn (m := m) (q := q) hh S forced ∧ FlexOn hh S (fun d ↦ large D d L) :=
  (Target.flex_ki_iff pm ok.bits pq).trans (flex_heavy pm pq room ok sec D pL)

theorem flex_heavy_all (ph : PolyBound h) (small : Negligible S.honestError)
    (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (D : Library m q) (pL : PolyBound L) :
    FlexAll hh S m q ↔
      FlexOn (m := m) (q := q) hh S forced ∧ FlexOn hh S (fun d ↦ large D d L) :=
  (Target.flex_all pm ok.bits pq ph room small).trans (flex_heavy pm pq room ok sec D pL)

theorem flex_short_all (ph : PolyBound h) (small : Negligible S.honestError)
    (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (few : PolyBound (fun z ↦ middle (q z))) :
    FlexAll hh S m q ↔ FlexOn (m := m) (q := q) hh S forced :=
  (Target.flex_all pm ok.bits pq ph room small).trans (flex_short pm pq room ok sec few)

theorem raw_heavy_ki (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (D : Library m q) (pL : PolyBound L) :
    (∀ {r : Nat → Nat}, PolyBound r → Binary.Universal.PlainKI hh S m q r) ↔
      RawOn (m := m) (q := q) hh S forced ∧ RawOn hh S (fun d ↦ large D d L) :=
  (Target.raw_ki_iff pm ok.bits pq).trans (raw_heavy pm pq room ok sec out D pL)

theorem raw_heavy_all (ph : PolyBound h) (small : Negligible S.honestError)
    (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (D : Library m q) (pL : PolyBound L) :
    RawAll hh S m q ↔
      RawOn (m := m) (q := q) hh S forced ∧ RawOn hh S (fun d ↦ large D d L) :=
  (Target.raw_all pm ok.bits pq ph room small).trans (raw_heavy pm pq room ok sec out D pL)

theorem raw_short_all (ph : PolyBound h) (small : Negligible S.honestError)
    (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (few : PolyBound (fun z ↦ middle (q z))) :
    RawAll hh S m q ↔ RawOn (m := m) (q := q) hh S forced :=
  (Target.raw_all pm ok.bits pq ph room small).trans (raw_short pm pq room ok sec out few)

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
