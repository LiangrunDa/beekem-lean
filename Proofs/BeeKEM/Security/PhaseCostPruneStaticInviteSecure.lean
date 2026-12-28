module

public import Proofs.BeeKEM.Security.PhaseCostPruneStaticInviteRun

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

namespace Invitations

open Live.Growing
open Broadcast.CommonRound
open Pack (throughRow Serial issued)

open Varying (height)
open Lottery.Audit (FlexClass)
open Oracle
open Teach.Meter (Catalog)
open Traffic.Bands.Mirror.Example.Meter (States FastTags flex_permits)

def catalog (m q : Nat → Nat) : Catalog m q (fun _ ↦ 1) (fun _ ↦ 2) :=
  Catalog.single (fun z ↦ field (m z) (q z)) (fun z ↦ code (m z) (q z))

def programs (bits m q N : Nat → Nat) : Programs (fields bits m q N) :=
  Greedy.Meter.programs (catalog m q) bits N

theorem fast (bits m q N : Nat → Nat) (pq : PolyBound q) :
    Greedy.Meter.Ready (programs bits m q N) := by
  have cost := ((PolyBound.const 6).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 14)
  have ready : (catalog m q).Ready := Catalog.single_ready cost (fun z ↦ within (m z) (q z))
  exact Greedy.Meter.catalog_ready _ _ _ ready

variable {P : Nat → Suite} {bits q N unit u : Nat → Nat}
    (M : Nat) (A : Sampling.Setup P bits) (pu : PolyBound unit) (pq : PolyBound q)

local notation "m0" => (fun _ : Nat ↦ M)

def policy (m q : Nat → Nat) : Lottery.FlexPolicy P bits m q (States P bits m) where
  unit := unit
  poly := pu
  base enc fill pad := enc = A.enc ∧ fill = A.fill ∧ pad = A.pad
  player G := ∃ a : Announced P bits m q,
    (∀ z t, Traffic.Bands.Mirror.Example.budget (a z t).value.batch ≤ q z) ∧ flexCode a = G

theorem member {d : Nat} (X : Announced P bits m0 q) (cheap : PolyBound u)
    (cost : FastTags X d u) :
    FlexClass (policy A pu m0 q) (Actor.tagged (flexCode X)) :=
  ⟨_,flex_permits X cheap cost ⟨X,fun z t ↦ (cost z t).2.1,rfl⟩,rfl⟩

variable
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem bounded {J : Cuts q N} {X : Derived.Actors P bits m0 q}
    (ok : FlexClass (policy A pu m0 q) X) :
    Bounded J (Varying.positive q) A.K A.e A.S
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) X (fields bits m0 q N) := by
  obtain ⟨C,⟨⟨a,room,rfl⟩,_⟩,rfl⟩ := ok
  exact ⟨M,_,Teach.no_exceptions,(full a room).supported⟩

variable
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

noncomputable def directory :=
  FixedCoins.flex (Sampling.Normalized.catalog (programs bits m0 q (fun _ ↦ 1)) pq
    (PolyBound.const 2) (fast _ _ _ _ pq)) (time q) A.T A.S A.e (height q) (policy A pu m0 q) A.enc

variable (ok : A.Fast) (correct : Negligible A.error)
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (directory M A pu pq))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (directory M A pu pq)))

include ok correct hk se

theorem secure :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    let good := fun X ↦ FlexClass (policy A pu m0 q) (Derived.actors X)
    L.Secure good ∧ ∀ X, good X →
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X) :=
  Sampling.Normalized.flex_secure (D := time q) (V := programs bits m0 q (fun _ ↦ 1))
    (Z := policy A pu m0 q) A ok pq (PolyBound.const 1) (PolyBound.const 2) correct
    (Grouped.Meter.whole_timely q) (fast _ _ _ _ pq) hk se ⟨rfl,rfl,rfl⟩
    (fun _ ↦ bounded M A pu)

theorem flex {d : Nat} (X : Announced P bits m0 q) (cheap : PolyBound u)
    (cost : FastTags X d u) :
    let L := Derived.family M q (height q) (Varying.positive q) A.K A.e A.S A.enc A.decode
    let B := Derived.plays (Actor.tagged (flexCode X))
    L.Indistinguishable B ∧
      (Derived.executions M q (height q) (Varying.positive q) A.K A.e A.enc A.decode B).Correct L.law ∧
      UniformSmall (L.excess B) := by
  have h := secure M A pu pq ok correct hk se
  have good : FlexClass (policy A pu m0 q)
      (Derived.actors (Derived.plays (Actor.tagged (flexCode X)))) := by
    rw [Derived.actors_plays]
    exact member M A pu X cheap cost
  exact ⟨h.1 _ good,h.2 _ good⟩

end Invitations

end Broadcasts

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
