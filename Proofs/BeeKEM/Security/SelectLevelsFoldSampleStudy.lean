module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace ByPrefix

open Registration
open Adaptive.Learning (Scheme)

structure Study (P : Nat → Suite) (bits m q h : Nat → Nat) where
  d : Target.Selectors m q
  play : ∀ z, Derived.Tagged (P z) (bits z) (m z) (q z)
  change : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)

namespace Study

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (E : Study P bits m q h) (B : Rules m q) (p : PublicEvent m)

def flex (S : Setup P bits) (T : FlexCase P bits m q) : Study P bits m q h :=
  ⟨T.d,fun z ↦ flexPlayer T.player 0 z,fun z ↦ Derived.transform (S.enc z) (S.decode z)⟩

def raw (A : RawCase P bits m q) : Study P bits m q h :=
  ⟨A.d,fun z _ ↦ rawPlayer q A.player 0 z,fun _ ↦ Data.unchanged⟩

def size (B : Rules m q) (L : Nat → Nat) (z : Nat) :=
  Adaptive.Learning.slots (q z) (B.size z) (L z)

def width (B : Rules m q) (L : Nat → Nat) (z : Nat) :=
  Adaptive.Learning.bits (m z) (q z) (B.size z) (L z)

noncomputable def panel (L : Nat → Nat) (z k : Nat) : Scheme (size B L z) (width B L z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact Replay.Samples.trial (q := q z) (hh z) (S.K z) (S.e z) (E.change z) k (E.play z) (S.S z)
    (Varying.positive q z) (E.d z).2.2.1 (B.entry z k) (relevant E.d p z k) (L z)

noncomputable def tests (L : Nat → Nat) (z k : Nat) :=
  E.panel hh S B p L z (clipped q z k)

def failure (D : Tables B L) : PublicEvent m := fun z k ↦
  Adaptive.Learning.fail (Varying.positive q z) k (E.d z).2.2.1 (B.entry z k)
    (relevant E.d p z k) (L := L z) ⟨D.get z k,D.limited z k⟩

noncomputable def weight (u : PublicEvent m) (z k : Nat) :=
  Replay.mass (Groups.originalRate (q := q z) (hh z) (S.K z) (S.e z)
    (E.change z) (clipped q z k) (E.play z) (S.S z) (fun _ ↦ u z (clipped q z k)))

noncomputable def loss (D : Tables B L) (z k : Nat) :=
  let j := clipped q z k
  let R : Adaptive.Learning.Directory (m z) (q z) (B.size z) (L z) :=
    ⟨D.get z j,D.limited z j⟩
  ENNReal.ofReal ((E.panel hh S B p L z j).risk R)

theorem compare (D : Tables B L) (z k : Nat) :
    let a := active (bits z) (E.weight hh S (E.failure B p D) z k)
    let b := E.loss hh S B p D z k
    a ≤ b ∧ b ≤ a + a := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let j := clipped q z k
  exact Replay.Samples.compare (q := q z) (hh z) (S.K z) (S.e z) (E.change z) j
    (E.play z) (S.S z) (Varying.positive q z) (E.d z).2.2.1 (B.entry z j)
    (relevant E.d p z j) (L := L z) ⟨D.get z j,D.limited z j⟩

end Study

end ByPrefix

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
