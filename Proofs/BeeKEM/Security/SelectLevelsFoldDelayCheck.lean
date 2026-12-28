module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayLoss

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

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

def flex_run (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (C : FlexCase P bits m q)
    (D : Library m q) (w : Schedule q) (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d) :
    TaggedRun P bits m (expanded m q) :=
  (flex_plan C (D.split C.d pm pq) w r).output pm pq S j

theorem flex_says (C : FlexCase P bits m q) (D : Library m q) (w : Schedule q)
    (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d) :
    let c := flex_run pm pq S C D w r j
    c.flags = (fun z ↦ (D.split C.d pm pq).table z (r z)) ∧ c.C.d = shift C.d ∧
      Primary.FlexSays (Varying.positive (expanded m q)) S c (address pm pq C.d j) :=
  ⟨rfl,rfl,(flex_plan C (D.split C.d pm pq) w r).says pm pq S j⟩

def raw_run (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) (C : RawCase P bits m q)
    (D : Library m q) (w : Schedule q) (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d) :
    PlainRun P bits m (expanded m q) :=
  (raw_plan C (D.split C.d pm pq) w r).output pm pq S j

theorem raw_says (C : RawCase P bits m q) (D : Library m q) (w : Schedule q)
    (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d) :
    let c := raw_run pm pq S C D w r j
    c.flags = (fun z ↦ (D.split C.d pm pq).table z (r z)) ∧ c.C.d = shift C.d ∧
      Primary.RawSays (Varying.positive (expanded m q)) S c (address pm pq C.d j) :=
  ⟨rfl,rfl,(raw_plan C (D.split C.d pm pq) w r).says pm pq S j⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def FlexCheck (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) :=
  ∀ (C : FlexCase P bits m q) (D : Library m q) (w : Schedule q)
    (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d),
    Negligible fun z ↦ magnitude (flexEvent (Varying.positive (expanded m q)) S
      (flex_run pm pq S C D w r j).C (vote m)) z 1

theorem flex_necessary (all : Target.FlexTest (Varying.positive (expanded m q)) S m (expanded m q)) :
    FlexCheck pm pq S := by
  intro C D w r j
  let B := (flex_run pm pq S C D w r j).C
  have yes := (flex_says (S := S) pm pq C D w r j).2.2
  exact ((all B.d B.player B.fast B.before).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)).mono
    fun z ↦ (yes.rate z).ge

include room ok in
theorem flex_near (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S))
    (pass : FlexCheck pm pq S) (C : FlexCase P bits m q) (D : Library m q) :
    Residual.Close (totalFlex hh S C.player)
      (fun z k ↦ flexEvent hh S C (D.missed C.d) z (clipped q z k)) := by
  obtain ⟨w,r,j,ε,small,le⟩ := flex_loss (hh := hh) pm pq room ok sec C D
  exact ⟨_,small.add ((pass C D w r j).mul_poly (charge_poly pm pq D C.d)),le⟩

def RawCheck (pm : PolyBound m) (pq : PolyBound q) (S : Setup P bits) :=
  ∀ (C : RawCase P bits m q) (D : Library m q) (w : Schedule q)
    (r : Pinned.Choice (D.groups pm pq)) (j : Cells C.d),
    Negligible fun z ↦ magnitude (rawEvent (Varying.positive (expanded m q)) S
      (raw_run pm pq S C D w r j).C (vote m)) z 1

theorem raw_necessary (all : Target.RawTest (Varying.positive (expanded m q)) S m (expanded m q)) :
    RawCheck pm pq S := by
  intro C D w r j
  let B := (raw_run pm pq S C D w r j).C
  have yes := (raw_says (S := S) pm pq C D w r j).2.2
  exact ((all B.d B.player B.fast B.before).schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)).mono
    fun z ↦ (yes.rate z).ge

include room ok in
theorem raw_near (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J))
    (pass : RawCheck pm pq S) (C : RawCase P bits m q) (D : Library m q) :
    Residual.Close (totalRaw m q h hh S C.player)
      (fun z k ↦ rawEvent hh S C (D.missed C.d) z (clipped q z k)) := by
  obtain ⟨w,r,j,ε,small,le⟩ := raw_loss (hh := hh) pm pq room ok sec out C D
  exact ⟨_,small.add ((pass C D w r j).mul_poly (charge_poly pm pq D C.d)),le⟩

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
