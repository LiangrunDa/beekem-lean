module

public import Proofs.BeeKEM.Security.PhaseCostPruneAdviceDevices

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Pack (Feature Online)
open Pack.Meter (Slicer)
open Cost (Tick)
open Wide.Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Lottery (RawPolicy FlexPolicy)
open Compile (OriginalTests DerivedTests)
open Batch.Path
open Residual (Amount magnitude)
open scoped ENNReal

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N B W : Nat → Nat}
    {J : Cuts q N} {F : Fields bits m q N W}

inductive RawCert (R : Schedules J) (V : Programs F) (pos : ∀ z, 0 < B z)
    (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * Wide.budget q z) where
  | run (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (A : Actor.Original P bits m σ)
      (a : Notes bits m q N B W) (space : PolyBound
        (fun z ↦ Advice.length (bits z) (m z) (q z) (N z) (B z) (W z)))
      (load : Timely R) (ready : Greedy.Meter.Ready V)
      (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A) :
      RawCert R V pos Y (rawTests J F pos hh e fill pad (originals q A) a)
        (rawDevices R V pos hh e fill pad A a)

inductive FlexCert (R : Schedules J) (V : Programs F) (pos : ∀ z, 0 < B z)
    (Y : FlexPolicy P bits m q σ) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ B z * Wide.budget q z) where
  | run (hh : ∀ z, 0 < h z) (enc : ∀ z, (P z).DK → Bits (bits z))
      (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (T : DerivedCode P bits m q σ)
      (a : Notes bits m q N B W) (space : PolyBound
        (fun z ↦ Advice.length (bits z) (m z) (q z) (N z) (B z) (W z)))
      (load : Timely R) (ready : Greedy.Meter.Ready V)
      (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y T) :
      FlexCert R V pos Y e (flexTests J F pos hh e fill pad enc (Actor.tagged T) a)
        (flexDevices R V pos hh e enc fill pad T a)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawGames (h : Nat → Nat) (R : Schedules J) (V : Programs F) (pos : ∀ z, 0 < B z)
    (Y : RawPolicy P bits m σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (RawCert (h := h) R V pos Y) Y.unit e

abbrev FlexGames (h : Nat → Nat) (R : Schedules J) (V : Programs F) (pos : ∀ z, 0 < B z)
    (Y : FlexPolicy P bits m q σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (FlexCert (h := h) R V pos Y e) Y.unit enc

variable {R : Schedules J} {V : Programs F} {pos : ∀ z, 0 < B z}
    (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pN : PolyBound N) (pB : PolyBound B) (pW : PolyBound W)
    (load : Timely R) (ready : Greedy.Meter.Ready V)

section Original

variable {Y : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}

def rawGames (G : RawGames h R V pos Y S len e) :
    OriginalGames m q h B S e where
  len := len
  fastH := OriginalTests.Key (RawCert R V pos Y) Y.unit
  fastE := OriginalTests.Cipher (RawCert R V pos Y) Y.unit
  fastO := OriginalTests.Output (RawCert R V pos Y) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

include pn pm pq ph pN pB pW load ready

theorem raw_runs (G : RawGames h R V pos Y S len e) (base : Y.base e fill pad)
    (actor : RawPolicy.Allowed Y q A) (a : Notes bits m q N B W) :
    (rawGames G).Runs (rawTests J F pos hh e fill pad (originals q A) a) := by
  have cert := RawCert.run (R := R) (V := V) (pos := pos) (Y := Y) hh e fill pad A a
    (length_poly pn pm pq pN pB pW) load ready base actor
  obtain ⟨b,pb,table⟩ := load
  obtain ⟨p,pp,cheap⟩ := ready
  obtain ⟨u,pu,active⟩ := actor.2
  have fit : ReadyAt V a p := fun z k hk ↦ cheap z k hk (a z).1
  obtain ⟨key,cipher,out⟩ := OriginalTests.permits
    (pB.mul (pq.add (PolyBound.const 1))).clog_two ph (sizes_poly pm pq ph)
    (budget_poly pn pm pq ph pN pB pW pb pu pp) Y.poly cert
    (raw_bounded R V pos hh e fill pad A a table fit active)
  exact ⟨key,cipher,out⟩

end Original

section DerivedOutput

variable {Y : FlexPolicy P bits m q σ} {T : DerivedCode P bits m q σ}

def flexGames (G : FlexGames h R V pos Y S len e enc) :
    DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (FlexCert R V pos Y e) Y.unit
  fastE := DerivedTests.Cipher (FlexCert R V pos Y e) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

include pn pm pq ph pN pB pW load ready

theorem flex_runs (G : FlexGames h R V pos Y S len e enc) (base : Y.base enc fill pad)
    (actor : FlexPolicy.Allowed Y T) (a : Notes bits m q N B W) :
    (flexGames G).Runs (L := B) (flexTests J F pos hh e fill pad enc (Actor.tagged T) a) := by
  have cert := FlexCert.run (R := R) (V := V) (pos := pos) (Y := Y) (e := e)
    hh enc fill pad T a (length_poly pn pm pq pN pB pW) load ready base actor
  obtain ⟨b,pb,table⟩ := load
  obtain ⟨p,pp,cheap⟩ := ready
  obtain ⟨u,pu,active⟩ := actor.2
  have fit : ReadyAt V a p := fun z k hk ↦ cheap z k hk (a z).1
  obtain ⟨key,cipher⟩ := DerivedTests.permits
    (pB.mul (pq.add (PolyBound.const 1))).clog_two ph (sizes_poly pm pq ph)
    (budget_poly pn pm pq ph pN pB pW pb pu pp) Y.poly cert
    (flex_bounded R V pos hh e enc fill pad T a table fit active)
  exact ⟨key,cipher⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice.Meter
