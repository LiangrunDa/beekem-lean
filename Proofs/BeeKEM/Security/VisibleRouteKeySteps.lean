module

public import Proofs.BeeKEM.Security.VisibleRouteAll
public import Proofs.BeeKEM.Security.VisibleRouteSecretValue

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace Wallet

open FrontierBound
open Pinned (Schedule)
open Agreement

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {d : Nat}
    {u : Many.Test m q}

open VisibleRoute.Secret (flexValue rawValue)
open VisibleRoute.Prefix (combine)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)

variable {fill : ∀ z, (P z).SK}

def FlexKeys (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (u : Many.Test m q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q),
    Many.Isolated.FlexYes hh S w u C.player → Adjacent m q w (flexValue hh S fill C.player)

def flexPublic (pq : PolyBound q) (fill : ∀ z, (P z).SK) (w : Schedule q)
    (C : FlexCase P bits m q) : FlexCase P bits m q :=
  ⟨_,C.d,PublicKeys.tagged fill w C.player,PublicKeys.flex_fast pq C.fast fill w,
    PublicKeys.flex_before C.before fill w⟩

include pq in
theorem flex_keys (all : Target.FlexTest hh S m q) : FlexKeys hh S fill u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w _
  apply Adjacent.of_all
  intro a
  let B := flexPublic pq fill w C
  have low := (all B.d (VisibleRoute.Prefix.flex a B.player)
    (VisibleRoute.Prefix.flex_fast a pq B.fast)
    (VisibleRoute.Prefix.flex_before a B.before)).schedule w.win w.pos
  simpa only [Phase.Private.flex_eq,magnitude,B,flexPublic,VisibleRoute.Secret.flex_value] using low

include pm pq in
theorem flex_of_keys
    (base : ∀ C : FlexCase P bits m q, UniformSmall (flexKI S hh (VisibleRoute.flex C.player)))
    (keys : FlexKeys hh S fill u) : Transfer.FlexTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w yes
  have low := (base (flexPublic pq fill w C)).schedule w.win w.pos
  have near := (keys C w yes).ends pm pq
  simp only [VisibleRoute.Secret.flex_end] at near
  simp only [Phase.Private.flex_eq,magnitude,flexPublic,VisibleRoute.Secret.flex_base] at low
  apply (combine near low).mono
  intro z
  rw [magnitude,yes.rate]

def RawKeys (hh : ∀ z, 0 < h z) (S : Setup P bits) (fill : ∀ z, (P z).SK)
    (u : Many.Test m q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q),
    Many.Isolated.RawYes hh S w u C.player → Adjacent m q w (rawValue hh S fill C.player q)

def rawPublic (pq : PolyBound q) (fill : ∀ z, (P z).SK) (w : Schedule q)
    (C : RawCase P bits m q) : RawCase P bits m q :=
  ⟨_,C.d,PublicKeys.original fill w C.player,PublicKeys.raw_fast pq C.fast fill w,
    PublicKeys.raw_before C.before fill w⟩

include pq in
theorem raw_keys (all : Target.RawTest hh S m q) : RawKeys hh S fill u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w _
  apply Adjacent.of_all
  intro a
  let B := rawPublic pq fill w C
  have low := (all B.d (VisibleRoute.Prefix.raw a B.player)
    (VisibleRoute.Prefix.raw_fast a pq B.fast)
    (VisibleRoute.Prefix.raw_before a B.before)).schedule w.win w.pos
  simpa only [Phase.Private.raw_eq,magnitude,B,rawPublic,VisibleRoute.Secret.raw_value] using low

include pm pq in
theorem raw_of_keys
    (base : ∀ C : RawCase P bits m q, UniformSmall (rawKI S hh (VisibleRoute.raw C.player) q))
    (keys : RawKeys hh S fill u) : Transfer.RawTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w yes
  have low := (base (rawPublic pq fill w C)).schedule w.win w.pos
  have near := (keys C w yes).ends pm pq
  simp only [VisibleRoute.Secret.raw_end] at near
  simp only [Phase.Private.raw_eq,magnitude,rawPublic,VisibleRoute.Secret.raw_base] at low
  apply (combine near low).mono
  intro z
  rw [magnitude,yes.rate]

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
