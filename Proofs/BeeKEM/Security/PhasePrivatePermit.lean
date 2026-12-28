module

public import Proofs.BeeKEM.Security.PhasePrivateMix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Wide.Select.Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Compile (OriginalTests DerivedTests)

variable {P : Nat → Suite} {bits m q h L r p unit : Nat → Nat} {X : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

variable (A : DrawCode r X) (pr : PolyBound r) (ready : Fast A)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : Lottery.Short L)
    (pu : PolyBound unit)

include pr ready pm pq ph pl pu

theorem raw_permits {D : Nat → Randomize.Original P bits m q h L}
    (V : ∀ i, Compile.Original.Devices (D i false))
    (inner : ∃ v, PolyBound v ∧ ∀ i, Compile.Original.Bounded (V i) v)
    (G : OriginalTests S len (Issued (rawDevices A V)) unit e) :
    ∃ L' : OriginalGames m q h (product (count r) L) S e, L'.Runs (Randomize.raw (count r) D false) := by
  let cert := Issued (rawDevices A V)
  let L' : OriginalGames m q h (product (count r) L) S e := {
    len := len
    fastH := OriginalTests.Key cert unit
    fastE := OriginalTests.Cipher cert unit
    fastO := OriginalTests.Output cert unit
    independent := G.independent
    lengths := G.lengths
    nike := G.nike
    se := G.se
    output := G.output }
  obtain ⟨b,pb,price⟩ := raw_fast A V pr ready inner
  obtain ⟨a,c,o⟩ := OriginalTests.permits (cert := cert) (slots_short pr pq pl)
    ph (sizes_poly pm pq ph) pb pu (.same) price
  exact ⟨L',a,c,o⟩

theorem flex_permits {D : Nat → Randomize.Derived P bits m q h L}
    (V : ∀ i, Flex.Machine.Devices (D i false))
    (inner : ∃ v, PolyBound v ∧ ∀ i, Flex.Machine.Bounded (V i) v)
    (G : DerivedTests S len (Issued (flexDevices A V)) unit enc) :
    ∃ L' : DerivedGames m q h S enc, L'.Runs (Randomize.flex (count r) D false) := by
  let cert := Issued (flexDevices A V)
  let L' : DerivedGames m q h S enc := {
    len := len
    fastH := DerivedTests.Key cert unit
    fastE := DerivedTests.Cipher cert unit
    uniformKey := G.uniformKey
    independent := G.independent
    lengths := G.lengths
    nike := G.nike
    se := G.se }
  obtain ⟨b,pb,price⟩ := flex_fast A V pr ready inner
  obtain ⟨a,c⟩ := DerivedTests.permits (cert := cert) (slots_short pr pq pl)
    ph (sizes_poly pm pq ph) pb pu (.same) price
  exact ⟨L',a,c⟩

end Proofs.BeeKEM.Security.Live.Phase.Private
