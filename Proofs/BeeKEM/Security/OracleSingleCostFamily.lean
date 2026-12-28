module

public import Proofs.BeeKEM.Security.OracleSingleCostLaw
public import Proofs.BeeKEM.Security.OracleSingleSelect
public import Proofs.BeeKEM.Security.SelectCostMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Oracle.Single.Meter (keyOverhead_poly overhead_poly)
open _root_.Proofs.BeeKEM.Security.Wave (Observers)

namespace RawGroups

open Raw.Machine (QueryTime SingleTime limit_poly oracle_time)
open Raw (Random PublicSide)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}
    {D : Plans P W n h N Q L}

def QueriesTimed (V : Devices D) (unit : Nat → Nat) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → QueryTime (decode (V z k)) (unit z+1) (b z)

def SingleTimed (V : Devices D) (unit : Nat → Nat) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → SingleTime (decode (V z k)) (unit z+1) (b z)

variable {V : Devices D}

theorem oracle_timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : QueriesTimed V unit ∧ SingleTimed V unit := by
  have base := limit_poly ph pn (pp.add (PolyBound.const 10))
  have key := (base.add (keyOverhead_poly pn)).mul (pu.add (PolyBound.const 1))
  have enc := (base.add (overhead_poly pn)).mul (pu.add (PolyBound.const 1))
  have law := fun z k pos ↦ oracle_time (decode (V z k)) (decode_steps (budget z k pos)) (unit z+1)
  exact ⟨⟨_, key, fun z k pos ↦ (law z k pos).1⟩, ⟨_, enc, fun z k pos ↦ (law z k pos).2⟩⟩

variable (cert : Certificate P W n h N Q L) (unit : Nat → Nat)

def QueriesAllowed (a : Oracle.KeyPrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧
      a = Oracle.keyPrograms (left D) ∧ QueriesTimed V unit

def SingleAllowed (a : Oracle.Single.Programs P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧
      a = Oracle.Single.programs (right D) N ∧ SingleTimed V unit

structure OracleCovers (fastH : Oracle.KeyPrograms P (Random P W n h N) → Prop)
    (fastE : Oracle.Single.Programs P (Random P W n h N) → Prop)
    (fastO : Observers P n (PublicSide P W n h N) → Prop) : Prop where
  keys : ∀ a, QueriesAllowed cert unit a → fastH a
  cipher : ∀ a, SingleAllowed cert unit a → fastE a
  final : ∀ a, OutAllowed cert unit a → fastO a

theorem oracle_covers :
    OracleCovers cert unit (QueriesAllowed cert unit) (SingleAllowed cert unit) (OutAllowed cert unit) :=
  ⟨fun _ x ↦ x, fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : Oracle.KeyPrograms P (Random P W n h N) → Prop}
    {fastE : Oracle.Single.Programs P (Random P W n h N) → Prop}
    {fastO : Observers P n (PublicSide P W n h N) → Prop}

theorem OracleCovers.permitted (c : OracleCovers cert unit fastH fastE fastO)
    (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p) :
    fastH (Oracle.keyPrograms (left D)) ∧ fastE (Oracle.Single.programs (right D) N) ∧
      fastO (terminal D) := by
  obtain ⟨a, b⟩ := oracle_timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.cipher _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, b⟩,
    c.final _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, (timed ph pn pp pu budget).2.2⟩⟩

end RawGroups

namespace FlexGroups

open Flex.Machine (QueryTime SingleTime limit_poly oracle_time)
open Flex (Random)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}
    {D : Plans P W n h N Q L}

def QueriesTimed (V : Devices D) (unit : Nat → Nat) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → QueryTime (decode (V z k)) (unit z+1) (b z)

def SingleTimed (V : Devices D) (unit : Nat → Nat) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → SingleTime (decode (V z k)) (unit z+1) (b z)

variable {V : Devices D}

theorem oracle_timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : QueriesTimed V unit ∧ SingleTimed V unit := by
  have base := limit_poly ph pn (pp.add (PolyBound.const 10))
  have key := (base.add (keyOverhead_poly (pn.add (PolyBound.const 1)))).mul (pu.add (PolyBound.const 1))
  have enc := (base.add (overhead_poly pn)).mul (pu.add (PolyBound.const 1))
  have law := fun z k pos ↦ oracle_time (decode (V z k)) (decode_steps (budget z k pos)) (unit z+1)
  exact ⟨⟨_, key, fun z k pos ↦ (law z k pos).1⟩, ⟨_, enc, fun z k pos ↦ (law z k pos).2⟩⟩

variable (cert : Flex.Machine.Certificate P W n h N (groupedCount Q L)) (unit : Nat → Nat)

def QueriesAllowed (a : Oracle.KeyPrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert (flatten D) (install V) ∧
      a = Oracle.keyPrograms (left D) ∧ QueriesTimed V unit

def SingleAllowed (a : Oracle.Single.Programs P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert (flatten D) (install V) ∧
      a = Oracle.Single.programs (right D) N ∧ SingleTimed V unit

structure OracleCovers (fastH : Oracle.KeyPrograms P (Random P W n h N) → Prop)
    (fastE : Oracle.Single.Programs P (Random P W n h N) → Prop) : Prop where
  keys : ∀ a, QueriesAllowed cert unit a → fastH a
  cipher : ∀ a, SingleAllowed cert unit a → fastE a

theorem oracle_covers :
    OracleCovers cert unit (QueriesAllowed cert unit) (SingleAllowed cert unit) :=
  ⟨fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : Oracle.KeyPrograms P (Random P W n h N) → Prop}
    {fastE : Oracle.Single.Programs P (Random P W n h N) → Prop}

theorem OracleCovers.permitted (c : OracleCovers cert unit fastH fastE)
    (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert (flatten D) (install V)) (budget : Bounded V p) :
    fastH (Oracle.keyPrograms (left D)) ∧ fastE (Oracle.Single.programs (right D) N) := by
  obtain ⟨a, b⟩ := oracle_timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.cipher _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, b⟩⟩

end FlexGroups

end Proofs.BeeKEM.Security.Live.Wide.Select
