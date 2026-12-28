module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofGroup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

namespace LeafTests

open Replay.Nearby (Near)
variable {R : Nat → Nat} {C : References m q} {G : Grouping m q} {r l : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

variable (pm : PolyBound m) (pq : PolyBound q)

variable {s : Schedule q}

def FlexMarked (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (C : References m q) (R : Nat → Nat) (j : Keys G r l) (T : FlexCase P bits m q) :=
  ∀ z b ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) (Derived.transform (S.enc z) (S.decode z))
      (fun x ↦ flexPlayer T.player 0 z (Derived.tags x)) (s.win z) b ω
    Game.Accept (s.win z) true t → Marked T.d C R j z (s.win z) t

def FlexCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (d : Target.Selectors m q)
    (s : Schedule q) (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l a b : Nat) :=
  ∀ (j : Keys G r l) (T : FlexCase P bits m q), T.d = d →
    FlexMarked hh S s C R j T → FlexHoldout hh S s T a b → Precise s a (flexKI S hh T.player)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_of_gap (yes : Gap.FlexCheck hh S d s C R G r l a b) :
    FlexCheck hh S d s C R G r l a b :=
  fun j T eq on ↦ yes (one j) T eq (fun z b ω hit ↦ (on z b ω hit).1)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem flex_to_gap (yes : FlexCheck hh S d s C R G r l a b) :
    Gap.FlexCheck hh S d s C R (groups pm pq G r l) r l a b :=
  fun j T eq on ↦ yes (decode pm pq j) T eq
    (fun z b ω hit ↦ marked pm pq (j := j) (s.pos z) (on z b ω hit))

def RawMarked (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (C : References m q) (R : Nat → Nat) (j : Keys G r l) (A : RawCase P bits m q) :=
  ∀ z b ω,
    let t := Endpoint.run
      (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)) Data.unchanged
      (fun _ ↦ rawPlayer q A.player 0 z) (s.win z) b ω
    Game.Accept (s.win z) true t → Marked A.d C R j z (s.win z) t

def RawCheck (hh : ∀ z, 0 < h z) (S : Setup P bits) (d : Target.Selectors m q)
    (s : Schedule q) (C : References m q) (R : Nat → Nat) (G : Grouping m q) (r l a b : Nat) :=
  ∀ (j : Keys G r l) (A : RawCase P bits m q), A.d = d →
    RawMarked hh S s C R j A → RawHoldout hh S s A a b → Precise s a (rawKI S hh A.player q)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_of_gap (yes : Gap.RawCheck hh S d s C R G r l a b) :
    RawCheck hh S d s C R G r l a b :=
  fun j A eq on ↦ yes (one j) A eq (fun z b ω hit ↦ (on z b ω hit).1)

omit [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem raw_to_gap (yes : RawCheck hh S d s C R G r l a b) :
    Gap.RawCheck hh S d s C R (groups pm pq G r l) r l a b :=
  fun j A eq on ↦ yes (decode pm pq j) A eq
    (fun z b ω hit ↦ marked pm pq (j := j) (s.pos z) (on z b ω hit))

end LeafTests

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
