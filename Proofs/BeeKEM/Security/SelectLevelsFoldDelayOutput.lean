module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayClose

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

abbrev Cells (d : Target.Selectors m q) := ∀ z, Fin (Primary.width d z)

def address (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (j : Cells d) : Addresses m (expanded m q) :=
  Primary.decode pm (Forecast.poly pm pq) (shift d) j

variable (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits)
open Cutoff (screen blank Enforces scored)

def FlexPlan.select (J : FlexPlan P bits m q) (j : Cells J.C.d) :
    TaggedRun P bits m (expanded m q) :=
  (J.run pm pq S).restrict (Forecast.poly pm pq) (Primary.stamp pm (Forecast.poly pm pq) (shift J.C.d) j)

def FlexPlan.output (J : FlexPlan P bits m q) (j : Cells J.C.d) :
    TaggedRun P bits m (expanded m q) :=
  (J.select pm pq S j).restrict (Forecast.poly pm pq)
    (screen (blank m (expanded m q)) (shift J.C.d) pm (Forecast.poly pm pq))

theorem FlexPlan.says (J : FlexPlan P bits m q) (j : Cells J.C.d) :
    Primary.FlexSays (Varying.positive (expanded m q)) S (J.output pm pq S j) (address pm pq J.C.d j) := by
  let B := J.select pm pq S j
  let v := screen (blank m (expanded m q)) B.C.d pm (Forecast.poly pm pq)
  have guard : Enforces B.C.d (scored B.C.d) v := Cutoff.keep pm (Forecast.poly pm pq) B.C.d
  have supported : Primary.FlexSupports (Varying.positive (expanded m q)) S B (address pm pq J.C.d j) :=
    Primary.flex_select pm (Forecast.poly pm pq) (J.run pm pq S) j
  intro z bit ω t h
  have ready := Cutoff.flex_guess (hh := (Varying.positive (expanded m q))) (S := S)
    (Forecast.poly pm pq) (first _) B.C guard z bit ω h
  exact Primary.flex_wrapped (Forecast.poly pm pq) v supported z bit ω ready.1

def RawPlan.select (J : RawPlan P bits m q) (j : Cells J.C.d) :
    PlainRun P bits m (expanded m q) :=
  (J.run pm pq S).restrict (Forecast.poly pm pq) (Primary.stamp pm (Forecast.poly pm pq) (shift J.C.d) j)

def RawPlan.output (J : RawPlan P bits m q) (j : Cells J.C.d) :
    PlainRun P bits m (expanded m q) :=
  (J.select pm pq S j).restrict (Forecast.poly pm pq)
    (screen (blank m (expanded m q)) (shift J.C.d) pm (Forecast.poly pm pq))

theorem RawPlan.says (J : RawPlan P bits m q) (j : Cells J.C.d) :
    Primary.RawSays (Varying.positive (expanded m q)) S (J.output pm pq S j) (address pm pq J.C.d j) := by
  let B := J.select pm pq S j
  let v := screen (blank m (expanded m q)) B.C.d pm (Forecast.poly pm pq)
  have guard : Enforces B.C.d (scored B.C.d) v := Cutoff.keep pm (Forecast.poly pm pq) B.C.d
  have supported : Primary.RawSupports (Varying.positive (expanded m q)) S B (address pm pq J.C.d j) :=
    Primary.raw_select pm (Forecast.poly pm pq) (J.run pm pq S) j
  intro z bit ω t h
  have ready := Cutoff.raw_guess (hh := (Varying.positive (expanded m q))) (S := S)
    (Forecast.poly pm pq) (first _) B.C guard z bit ω h
  exact Primary.raw_wrapped (Forecast.poly pm pq) v supported z bit ω ready.1

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
