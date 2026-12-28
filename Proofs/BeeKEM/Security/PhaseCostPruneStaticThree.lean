module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

namespace Broadcasts

open Wide.Select.Meter (Actor)
open Growing.RepeatedRecovery
open Pack.Syntax (BatchCase)
open Traffic.Bands.Mirror.Example
open Traffic.Bands.Mirror.Example.Meter (Setup Direct Announced rawCode flexCode)

open Varying (height)
open Lottery.Audit (RawClass FlexClass)
open Oracle
open Cost (Tick)
open Traffic.Bands.Mirror.Example.Meter

variable {P : Nat → Suite} {bits early late unit fee : Nat → Nat}
    (watch : Nat → Watch) (axis : ∀ z, Fin (bits z))
    (A : Sampling.Setup P bits) (pu : PolyBound unit)

local notation "q0" => Three.capacity early late

def rawPlay (early late : Nat → Nat) (gate : ∀ z, (P z).PK → Tick Bool) :
    Wide.Actors P bits Three.users :=
  Actor.originals (Three.capacity early late)
    (rawCode (Three.plain (P := P) watch axis early late gate))

def flexPlay (early late : Nat → Nat)
    (gate : ∀ z, (Wide.Slot (Three.capacity early late z) → (P z).PK) → (P z).PK → Tick Bool) :
    Derived.Static P bits 2 (Three.capacity early late) :=
  Derived.plays (Actor.tagged (flexCode (Three.given (P := P) watch axis early late gate)))

theorem raw_member (pf : PolyBound fee) (gate : ∀ z, (P z).PK → Tick Bool)
    (cost : ∀ z v, (gate z v).steps ≤ fee z) :
    RawClass (rawPolicy A pu Three.users q0) q0 (rawPlay (P := P) watch axis early late gate) :=
  raw_allowed A pu _ (pf.add (PolyBound.const 5)) (Three.plain_fast (P := P) watch axis gate cost)

theorem flex_member (pf : PolyBound fee)
    (gate : ∀ z, (Wide.Slot (q0 z) → (P z).PK) → (P z).PK → Tick Bool)
    (cost : ∀ z t v, (gate z t v).steps ≤ fee z) :
    FlexClass (flexPolicy A pu Three.users q0)
      (Derived.actors (flexPlay (P := P) watch axis early late gate)) := by
  rw [flexPlay, Derived.actors_plays]
  exact flex_allowed A pu _ (r := 0) (fun z ↦ ⟨fun _ ↦ (0,early z,0),fun _ ↦ ⟨0,rfl⟩⟩)
    (pf.add (PolyBound.const 5)) (Three.given_fast (P := P) watch axis gate cost)

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

    (ok : A.Fast) (correct : Negligible A.error)
    (pe : PolyBound early) (pl : PolyBound late) (pf : PolyBound fee)

include ok correct pf

theorem raw_three (gate : ∀ z, (P z).PK → Tick Bool)
    (cost : ∀ z v, (gate z v).steps ≤ fee z)
    (hk : RandomBits.Unary.HKR A.S A.T q0 (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawDir 2 A pu (Three.poly pe pl)))))
    (se : RandomBits.Unary.CPA A.S A.T q0 (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawDir 2 A pu (Three.poly pe pl))))
    (out : RandomBits.Unary.Root A.S A.T q0 A.e
      (RandomBits.Original.publicClass A.T (rawDir 2 A pu (Three.poly pe pl)))) :
    let L := protocol q0 (height q0) (Varying.positive q0) A.K A.e A.S 2
    let X := rawPlay (P := P) watch axis early late gate
    L.experiment.Indistinguishable X ∧
      (L.runs X).Correct L.experiment.law ∧ UniformSmall (L.experiment.excess X) := by
  have h := raw_secure 2 A pu (Three.poly pe pl) ok correct hk se out
  have good := raw_member (early := early) (late := late) watch axis A pu pf gate cost
  exact ⟨h.1 _ good, h.2 _ good⟩

theorem flex_three
    (gate : ∀ z, (Wide.Slot (q0 z) → (P z).PK) → (P z).PK → Tick Bool)
    (cost : ∀ z t v, (gate z t v).steps ≤ fee z)
    (hk : RandomBits.Unary.HKR A.S A.T q0 (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexDir 2 A pu (Three.poly pe pl)))))
    (se : RandomBits.Unary.CPA A.S A.T q0 (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexDir 2 A pu (Three.poly pe pl)))) :
    let L := Derived.family 2 q0 (height q0) (Varying.positive q0) A.K A.e A.S A.enc A.decode
    let X := flexPlay (P := P) watch axis early late gate
    L.Indistinguishable X ∧
      (Derived.executions 2 q0 (height q0) (Varying.positive q0) A.K A.e A.enc A.decode X).Correct
        L.law ∧ UniformSmall (L.excess X) := by
  have h := flex_secure 2 A pu (Three.poly pe pl) ok correct hk se
  have good := flex_member watch axis A pu pf gate cost
  exact ⟨h.1 _ good, h.2 _ good⟩

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
