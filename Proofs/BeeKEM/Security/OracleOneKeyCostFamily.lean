module

public import Proofs.BeeKEM.Security.OracleOneKeyCostRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Oracle.OneKey.Meter (overhead_poly)
open _root_.Proofs.BeeKEM.Security.Wave (Observers)

namespace RawGroups

open Raw.Machine (OneTime limit_poly one_time)
open Raw (Random PublicSide)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}
    {D : Plans P W n h N Q L}

def OneTimed (V : Devices D) (unit : Nat → Nat) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → OneTime (decode (V z k)) (unit z+1) (b z)

variable {V : Devices D}

theorem one_timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : OneTimed V unit ∧ SingleTimed V unit := by
  have base := limit_poly ph pn (pp.add (PolyBound.const 10))
  have key := (base.add (overhead_poly pn)).mul (pu.add (PolyBound.const 1))
  exact ⟨⟨_, key, fun z k pos ↦ one_time (decode (V z k)) (decode_steps (budget z k pos)) _⟩,
    (oracle_timed ph pn pp pu budget).2⟩

variable (cert : Certificate P W n h N Q L) (unit : Nat → Nat)

def OneAllowed (a : Oracle.OneKey.Programs P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧
      a = Oracle.OneKey.programs (left D) N ∧ OneTimed V unit

structure OneCovers (fastH : Oracle.OneKey.Programs P (Random P W n h N) → Prop)
    (fastE : Oracle.Single.Programs P (Random P W n h N) → Prop)
    (fastO : Observers P n (PublicSide P W n h N) → Prop) : Prop where
  keys : ∀ a, OneAllowed cert unit a → fastH a
  cipher : ∀ a, SingleAllowed cert unit a → fastE a
  final : ∀ a, OutAllowed cert unit a → fastO a

theorem one_covers :
    OneCovers cert unit (OneAllowed cert unit) (SingleAllowed cert unit) (OutAllowed cert unit) :=
  ⟨fun _ x ↦ x, fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : Oracle.OneKey.Programs P (Random P W n h N) → Prop}
    {fastE : Oracle.Single.Programs P (Random P W n h N) → Prop}
    {fastO : Observers P n (PublicSide P W n h N) → Prop}

theorem OneCovers.permitted (c : OneCovers cert unit fastH fastE fastO)
    (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p) :
    fastH (Oracle.OneKey.programs (left D) N) ∧ fastE (Oracle.Single.programs (right D) N) ∧
      fastO (terminal D) := by
  obtain ⟨a, b⟩ := one_timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.cipher _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, b⟩,
    c.final _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, (timed ph pn pp pu budget).2.2⟩⟩

end RawGroups

namespace FlexGroups

open Flex.Machine (OneTime limit_poly one_time)
open Flex (Random)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}
    {D : Plans P W n h N Q L}

def OneTimed (V : Devices D) (unit : Nat → Nat) : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → OneTime (decode (V z k)) (unit z+1) (b z)

variable {V : Devices D}

theorem one_timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : OneTimed V unit ∧ SingleTimed V unit := by
  have base := limit_poly ph pn (pp.add (PolyBound.const 10))
  have key := (base.add (overhead_poly (pn.add (PolyBound.const 1)))).mul (pu.add (PolyBound.const 1))
  exact ⟨⟨_, key, fun z k pos ↦ one_time (decode (V z k)) (decode_steps (budget z k pos)) _⟩,
    (oracle_timed ph pn pp pu budget).2⟩

variable (cert : Flex.Machine.Certificate P W n h N (groupedCount Q L)) (unit : Nat → Nat)

def OneAllowed (a : Oracle.OneKey.Programs P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound L ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert (flatten D) (install V) ∧
      a = Oracle.OneKey.programs (left D) (fun z ↦ N z+1) ∧ OneTimed V unit

structure OneCovers (fastH : Oracle.OneKey.Programs P (Random P W n h N) → Prop)
    (fastE : Oracle.Single.Programs P (Random P W n h N) → Prop) : Prop where
  keys : ∀ a, OneAllowed cert unit a → fastH a
  cipher : ∀ a, SingleAllowed cert unit a → fastE a

theorem one_covers :
    OneCovers cert unit (OneAllowed cert unit) (SingleAllowed cert unit) :=
  ⟨fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : Oracle.OneKey.Programs P (Random P W n h N) → Prop}
    {fastE : Oracle.Single.Programs P (Random P W n h N) → Prop}

theorem OneCovers.permitted (c : OneCovers cert unit fastH fastE)
    (pq : PolyBound Q) (pl : PolyBound L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert (flatten D) (install V)) (budget : Bounded V p) :
    fastH (Oracle.OneKey.programs (left D) (fun z ↦ N z+1)) ∧ fastE (Oracle.Single.programs (right D) N) := by
  obtain ⟨a, b⟩ := one_timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.cipher _ ⟨pq, pl, ph, pn, pu, D, V, valid, rfl, b⟩⟩

end FlexGroups

end Proofs.BeeKEM.Security.Live.Wide.Select
