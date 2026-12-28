module

public import Proofs.BeeKEM.Security.SelectPartitionFamily
public import Proofs.BeeKEM.Security.RawEfficient
public import Proofs.BeeKEM.Security.FlexEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Wave (Observers)

abbrev groupedCount (Q L : Nat → Nat) := fun z ↦ Q z * L z * Q z

theorem grouped_poly {Q L : Nat → Nat} (pq : PolyBound Q) (pl : PolyBound L) :
    PolyBound (groupedCount Q L) := (pq.mul pl).mul pq

namespace RawGroups

section Single

variable {P : Suite} {W : Type} {n h N Q L p : Nat}
    {D : Fin Q → Fin L → Raw.Cells P W n h N Q}

abbrev Code (D : Fin Q → Fin L → Raw.Cells P W n h N Q) :=
  ∀ i r, Raw.Machine.Code (D i r)

def decode (V : Code D) : Raw.Machine.Code (grouped D) :=
  fun j b ↦
    let z : Fin (Q*L) × Fin Q := finProdFinEquiv.symm j
    let t : Fin Q × Fin L := finProdFinEquiv.symm z.1
    let f := V t.1 t.2 z.2 b
    { run := fun ps w vs us ↦
        let y := f.run ps w vs us
        ⟨y.value, y.steps + 10⟩
      correct := f.correct }

theorem decode_steps {V : Code D} (budget : ∀ i r, Raw.Machine.Limited (V i r) p) :
    Raw.Machine.Limited (decode V) (p+10) := by
  intro j b ps w vs us
  let z : Fin (Q*L) × Fin Q := finProdFinEquiv.symm j
  let t : Fin Q × Fin L := finProdFinEquiv.symm z.1
  exact Nat.add_le_add_right (budget t.1 t.2 z.2 b ps w vs us) 10

end Single

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}
    {D : Plans P W n h N Q L}

abbrev Devices (D : Plans P W n h N Q L) := ∀ z k, Code (D z k)

def Bounded (V : Devices D) (p : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i r, Raw.Machine.Limited (V z k i r) (p z)

open Raw (Random PublicSide)
open Raw.Machine (KeyTime EncTime OutTime hk se out limit_poly time)

abbrev Certificate (P : Nat → Suite) (W : Nat → Type) (n h N Q L : Nat → Nat) :=
  ∀ D : Plans P W n h N Q L, Devices D → Prop

variable {D : Plans P W n h N Q L} (V : Devices D) (unit : Nat → Nat)

def TimedH : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → KeyTime (hk (decode (V z k))) (unit z+1) (b z)

def TimedE : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → EncTime (se (decode (V z k))) (unit z+1) (b z)

def TimedO : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → OutTime (out (decode (V z k))) (unit z+1) (b z)

variable {V unit}

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : TimedH V unit ∧ TimedE V unit ∧ TimedO V unit := by
  have poly := (limit_poly ph pn (pp.add (PolyBound.const 10))).mul (pu.add (PolyBound.const 1))
  have law := fun z k pos ↦ time (decode_steps (budget z k pos)) (unit z+1)
  exact ⟨⟨_, poly, fun z k pos ↦ (law z k pos).1⟩,
    ⟨_, poly, fun z k pos ↦ (law z k pos).2.1⟩,
    ⟨_, poly, fun z k pos ↦ (law z k pos).2.2⟩⟩

variable (cert : Certificate P W n h N Q L) (unit : Nat → Nat)

def KeysAllowed (a : NikePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧ a = left D ∧ TimedH V unit

def EncAllowed (a : SePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧ a = right D ∧ TimedE V unit

def OutAllowed (a : Observers P n (PublicSide P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧ a = terminal D ∧ TimedO V unit

structure Covers (fastH : NikePrograms P (Random P W n h N) → Prop)
    (fastE : SePrograms P (Random P W n h N) → Prop)
    (fastO : Observers P n (PublicSide P W n h N) → Prop) : Prop where
  keys : ∀ a, KeysAllowed cert unit a → fastH a
  cipher : ∀ a, EncAllowed cert unit a → fastE a
  final : ∀ a, OutAllowed cert unit a → fastO a

theorem covers :
    Covers cert unit (KeysAllowed cert unit) (EncAllowed cert unit) (OutAllowed cert unit) :=
  ⟨fun _ x ↦ x, fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {fastO : Observers P n (PublicSide P W n h N) → Prop}

theorem Covers.permitted (c : Covers cert unit fastH fastE fastO)
    (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p) :
    fastH (left D) ∧ fastE (right D) ∧ fastO (terminal D) := by
  obtain ⟨a, b, o⟩ := timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.cipher _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, b⟩,
    c.final _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, o⟩⟩

end RawGroups

namespace FlexGroups

section Single

variable {P : Suite} {W : Type} {n h N Q L p : Nat}
    {D : Fin Q → Fin L → Flex.Cells P W n h N Q}

abbrev Code (D : Fin Q → Fin L → Flex.Cells P W n h N Q) :=
  ∀ i r, Flex.Machine.Code (D i r)

def decode (V : Code D) : Flex.Machine.Code (grouped D) :=
  fun j b ↦
    let z : Fin (Q*L) × Fin Q := finProdFinEquiv.symm j
    let t : Fin Q × Fin L := finProdFinEquiv.symm z.1
    let f := V t.1 t.2 z.2 b
    { run := fun ps w pk vs ds ↦
        let y := f.run ps w pk vs ds
        ⟨y.value, y.steps + 10⟩
      correct := f.correct }

theorem decode_steps {V : Code D} (budget : ∀ i r, Flex.Machine.Limited (V i r) p) :
    Flex.Machine.Limited (decode V) (p+10) := by
  intro j b ps w pk vs ds
  let z : Fin (Q*L) × Fin Q := finProdFinEquiv.symm j
  let t : Fin Q × Fin L := finProdFinEquiv.symm z.1
  exact Nat.add_le_add_right (budget t.1 t.2 z.2 b ps w pk vs ds) 10

end Single

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}
    {D : Plans P W n h N Q L}

abbrev Devices (D : Plans P W n h N Q L) := ∀ z k, Code (D z k)

def Bounded (V : Devices D) (p : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i r, Flex.Machine.Limited (V z k i r) (p z)

open Flex.Machine (TimedH TimedE Covers Certificate)

def install (V : Devices D) : Flex.Machine.Devices (flatten D) := fun z k ↦ decode (V z k)

variable {V : Devices D} {cert : Certificate P W n h N (groupedCount Q L)}
    {fastH : NikePrograms P (Flex.Random P W n h N) → Prop}
    {fastE : SePrograms P (Flex.Random P W n h N) → Prop}

theorem install_bounded (budget : Bounded V p) :
    Flex.Machine.Bounded (install V) (fun z ↦ p z+10) :=
  fun z k pos ↦ decode_steps (budget z k pos)

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : TimedH (install V) unit ∧ TimedE (install V) unit :=
  Flex.Machine.timed ph pn (pp.add (PolyBound.const 10)) pu (install_bounded budget)

theorem permitted (c : Covers cert unit fastH fastE)
    (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit)
    (valid : cert (flatten D) (install V)) (budget : Bounded V p) :
    fastH (left D) ∧ fastE (right D) :=
  c.permitted (grouped_poly pq pl) ph pn (pp.add (PolyBound.const 10)) pu valid
    (install_bounded budget)

end FlexGroups

end Proofs.BeeKEM.Security.Live.Wide.Select
