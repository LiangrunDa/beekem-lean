module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsZero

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

abbrev CheckedFlex (P : Nat → Suite) (bits m q : Nat → Nat) :=
  {J : FlexPlan P bits m q // Clear J.C.d J.mask J.u}

def valid_flex (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (j : CheckedFlex P bits m q) :=
  flex_menu pm pq S j.val

abbrev CheckedRaw (P : Nat → Suite) (bits m q : Nat → Nat) :=
  {J : RawPlan P bits m q // Clear J.C.d J.mask J.u}

def valid_raw (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (j : CheckedRaw P bits m q) :=
  raw_menu pm pq S j.val

def valid_root (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
    (j : CheckedRaw P bits m q) :=
  raw_root pm pq S j.val

include ok

theorem CheckedFlex.close (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S)) (j : CheckedFlex P bits m q) :
    let a := j.val.run pm pq S
    Residual.Close (fun z _ ↦ totalFlex (Varying.positive (expanded m q)) S a.C.player z 1)
      (fun z _ ↦ flexEvent (Varying.positive (expanded m q)) S a.C
        (event (audit pm (Forecast.poly pm pq) a.C.d)) z 1) := by
  intro a
  obtain ⟨sparse,pass⟩ := Folded.Threshold.checked ok.bits sec
  have near := (Pinned.Ancestry.real pm (Forecast.poly pm pq) a.C.d).flex_active
    (hh := (Varying.positive (expanded m q))) pm (Forecast.poly pm pq) (Family.enough _) sparse a.C
  refine close_trans ?_ (one_close near).symm
  exact at_one (g := flexEvent (Varying.positive (expanded m q)) S a.C (overdue a.C.d))
    (u := flexEvent (Varying.positive (expanded m q)) S a.C
      ((Reads.book pm (Forecast.poly pm pq) a.flags).gap a.C.d (Slice.clear a.C.d)))
    ((Reads.book pm (Forecast.poly pm pq) a.flags).flex_gap pm (Forecast.poly pm pq)
      (Family.enough _) ok sparse a.C (pass j))
    (flex_zero pm (Forecast.poly pm pq) a.ordered)

theorem CheckedRaw.close (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J)) (j : CheckedRaw P bits m q) :
    let a := j.val.run pm pq S
    Residual.Close (fun z _ ↦ totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S a.C.player z 1)
      (fun z _ ↦ rawEvent (Varying.positive (expanded m q)) S a.C
        (event (audit pm (Forecast.poly pm pq) a.C.d)) z 1) := by
  intro a
  obtain ⟨sparse,pass⟩ := Folded.Threshold.checked ok.bits sec
  have near := (Pinned.Ancestry.real pm (Forecast.poly pm pq) a.C.d).raw_active
    (hh := (Varying.positive (expanded m q))) pm (Forecast.poly pm pq) (Family.enough _) sparse a.C
  refine close_trans ?_ (one_close near).symm
  exact at_one (g := rawEvent (Varying.positive (expanded m q)) S a.C (overdue a.C.d))
    (u := rawEvent (Varying.positive (expanded m q)) S a.C
      ((Reads.book pm (Forecast.poly pm pq) a.flags).gap a.C.d (Slice.clear a.C.d)))
    ((Reads.book pm (Forecast.poly pm pq) a.flags).raw_gap pm (Forecast.poly pm pq)
      (Family.enough _) ok sparse a.C (pass j) (out j))
    (raw_zero pm (Forecast.poly pm pq) a.ordered)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
