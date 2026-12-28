module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayPlanTotal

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Pinned.Ancestry (audit)
include ok

theorem FlexPlan.audit_close (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (J : FlexPlan P bits m q) :
    let a := J.run pm pq S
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
      (Family.enough _) ok sparse a.C (pass J))
    (flex_zero pm (Forecast.poly pm pq) a.ordered)

theorem RawPlan.audit_close (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (J : RawPlan P bits m q) :
    let a := J.run pm pq S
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
      (Family.enough _) ok sparse a.C (pass J) (out J))
    (raw_zero pm (Forecast.poly pm pq) a.ordered)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
