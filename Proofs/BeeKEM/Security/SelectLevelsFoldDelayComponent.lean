module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayOutput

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
open Cutoff (screen blank Enforces scored)

theorem FlexPlan.rate (J : FlexPlan P bits m q) (j : Cells J.C.d) (z : Nat) :
    let a := J.run pm pq S
    ENNReal.ofReal |component a.C.d (event (audit pm (Forecast.poly pm pq) a.C.d))
      (Primary.groups pm (Forecast.poly pm pq) a.C.d)
      (flexScore (Varying.positive (expanded m q)) S a.C) z 1 (j z)| =
    magnitude (flexEvent (Varying.positive (expanded m q)) S (J.output pm pq S j).C (vote m)) z 1 := by
  intro a
  let B := J.select pm pq S j
  let v := screen (blank m (expanded m q)) B.C.d pm (Forecast.poly pm pq)
  have guard : Enforces B.C.d (scored B.C.d) v := Cutoff.keep pm (Forecast.poly pm pq) B.C.d
  have eq : flexKI S (Varying.positive (expanded m q)) B.C.player z 1 =
      magnitude (flexEvent (Varying.positive (expanded m q)) S (J.output pm pq S j).C (vote m)) z 1 := by
    rw [← (J.says pm pq S j).rate]
    exact (Cutoff.flex_score B.C (first _) z).trans
      (Cutoff.flex_rate (Forecast.poly pm pq) (first _) B.C guard z).symm
  rw [← eq]
  let u := Primary.stamp pm (Forecast.poly pm pq) a.C.d j
  change _ = flexKI S (Varying.positive (expanded m q))
    (Pinned.selectFlex (Forecast.poly pm pq) (first _) u a.C).player z ((first (expanded m q)).win z)
  erw [Pinned.flex_rate,show u = Pinned.cell a.C.d (Primary.groups pm (Forecast.poly pm pq) a.C.d)
      (audit pm (Forecast.poly pm pq) a.C.d) j from rfl,magnitude,flexEvent,Pinned.event_cell]
  rfl

theorem RawPlan.rate (J : RawPlan P bits m q) (j : Cells J.C.d) (z : Nat) :
    let a := J.run pm pq S
    ENNReal.ofReal |component a.C.d (event (audit pm (Forecast.poly pm pq) a.C.d))
      (Primary.groups pm (Forecast.poly pm pq) a.C.d)
      (rawScore (Varying.positive (expanded m q)) S a.C) z 1 (j z)| =
    magnitude (rawEvent (Varying.positive (expanded m q)) S (J.output pm pq S j).C (vote m)) z 1 := by
  intro a
  let B := J.select pm pq S j
  let v := screen (blank m (expanded m q)) B.C.d pm (Forecast.poly pm pq)
  have guard : Enforces B.C.d (scored B.C.d) v := Cutoff.keep pm (Forecast.poly pm pq) B.C.d
  have eq : rawKI S (Varying.positive (expanded m q)) B.C.player (expanded m q) z 1 =
      magnitude (rawEvent (Varying.positive (expanded m q)) S (J.output pm pq S j).C (vote m)) z 1 := by
    rw [← (J.says pm pq S j).rate]
    exact (Cutoff.raw_score B.C (first _) z).trans
      (Cutoff.raw_rate (Forecast.poly pm pq) (first _) B.C guard z).symm
  rw [← eq]
  let u := Primary.stamp pm (Forecast.poly pm pq) a.C.d j
  change _ = rawKI S (Varying.positive (expanded m q))
    (Pinned.selectRaw (Forecast.poly pm pq) (first _) u a.C).player (expanded m q) z ((first (expanded m q)).win z)
  erw [Pinned.raw_rate,show u = Pinned.cell a.C.d (Primary.groups pm (Forecast.poly pm pq) a.C.d)
      (audit pm (Forecast.poly pm pq) a.C.d) j from rfl,magnitude,rawEvent,Pinned.event_cell]
  rfl

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
