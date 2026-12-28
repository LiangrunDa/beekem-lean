module

public import Proofs.BeeKEM.Security.LotteryCostDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open _root_.Proofs.BeeKEM.Security.Wave (Observers)

def Short (L : Nat → Nat) := PolyBound (fun z ↦ Nat.clog 2 (L z))

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q L p unit : Nat → Nat}

theorem short_pow {w : Nat → Nat} (pw : PolyBound w) :
    Short (fun z ↦ 2^w z) := by
  simp only [Short, Nat.clog_pow _ _ (by decide : 1 < 2)]
  exact pw

theorem Short.mul (pl : Short L) (pq : Short Q) :
    Short (fun z ↦ L z * Q z) := by
  obtain ⟨c,j,ok⟩ := PolyBound.add pl pq
  refine ⟨c,j, fun z hz ↦ le_trans ?_ (ok z hz)⟩
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem short_grouped (pq : PolyBound Q) (pl : Short L) : Short (groupedCount Q L) :=
  (Short.mul pq.clog_two pl).mul pq.clog_two

structure Budget (Q L h N unit : Nat → Nat) : Prop where
  queries : PolyBound Q
  seeds : Short L
  address : Short (groupedCount Q L)
  depth : PolyBound h
  keys : PolyBound N
  atomic : PolyBound unit
  sampling : PolyBound (fun z ↦ (8 * Nat.clog 2 (L z) + 16) * (unit z+1))

theorem budget_of_bounds (pq : PolyBound Q) (pl : Short L) (ph : PolyBound h)
    (pn : PolyBound N) (pu : PolyBound unit) : Budget Q L h N unit :=
  ⟨pq, pl, short_grouped pq pl, ph, pn, pu, (AddressSampler.sample_poly pl).mul (pu.add (PolyBound.const 1))⟩

namespace OriginalCost

open Raw (Random PublicSide)
open RawGroups (Plans Devices Certificate OneTimed SingleTimed TimedO left right terminal
  Bounded one_timed timed)

variable (cert : Certificate P W n h N Q L) (unit : Nat → Nat)

def Admitted (R : ∀ {D : Plans P W n h N Q L}, Devices D → Prop) : Prop :=
  Budget Q L h N unit ∧ ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧ R V

def Key (a : Oracle.OneKey.Programs P (Random P W n h N)) : Prop :=
  Admitted cert unit fun {D} V ↦ a = Oracle.OneKey.programs (left D) N ∧ OneTimed V unit

def Cipher (a : Oracle.Single.Programs P (Random P W n h N)) : Prop :=
  Admitted cert unit fun {D} V ↦ a = Oracle.Single.programs (right D) N ∧ SingleTimed V unit

def Output (a : Observers P n (PublicSide P W n h N)) : Prop :=
  Admitted cert unit fun {D} V ↦ a = terminal D ∧ TimedO V unit

variable {cert unit} {D : Plans P W n h N Q L} {V : Devices D}

theorem permitted (pq : PolyBound Q) (pl : Short L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (ok : cert D V) (cost : Bounded V p) :
    Key cert unit (Oracle.OneKey.programs (left D) N) ∧
      Cipher cert unit (Oracle.Single.programs (right D) N) ∧ Output cert unit (terminal D) := by
  have b := budget_of_bounds pq pl ph pn pu
  obtain ⟨l, r⟩ := one_timed ph pn pp pu cost
  exact ⟨⟨b, D, V, ok, rfl, l⟩, ⟨b, D, V, ok, rfl, r⟩,
    ⟨b, D, V, ok, rfl, (timed ph pn pp pu cost).2.2⟩⟩

end OriginalCost

namespace DerivedCost

open Flex (Random)
open FlexGroups (Plans Devices OneTimed SingleTimed left right Bounded one_timed)

abbrev Certificate (P : Nat → Suite) (W : Nat → Type) (n h N Q L : Nat → Nat) :=
  ∀ D : Plans P W n h N Q L, Devices D → Prop

variable (cert : Certificate P W n h N Q L) (unit : Nat → Nat)

def Admitted (R : ∀ {D : Plans P W n h N Q L}, Devices D → Prop) : Prop :=
  Budget Q L h N unit ∧ ∃ D : Plans P W n h N Q L, ∃ V : Devices D, cert D V ∧ R V

def Key (a : Oracle.OneKey.Programs P (Random P W n h N)) : Prop :=
  Admitted cert unit fun {D} V ↦
    a = Oracle.OneKey.programs (left D) (fun z ↦ N z+1) ∧ OneTimed V unit

def Cipher (a : Oracle.Single.Programs P (Random P W n h N)) : Prop :=
  Admitted cert unit fun {D} V ↦ a = Oracle.Single.programs (right D) N ∧ SingleTimed V unit

variable {cert unit} {D : Plans P W n h N Q L} {V : Devices D}

theorem permitted (pq : PolyBound Q) (pl : Short L) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (ok : cert D V) (cost : Bounded V p) :
    Key cert unit (Oracle.OneKey.programs (left D) (fun z ↦ N z+1)) ∧
      Cipher cert unit (Oracle.Single.programs (right D) N) := by
  have b := budget_of_bounds pq pl ph pn pu
  obtain ⟨l, r⟩ := one_timed ph pn pp pu cost
  exact ⟨⟨b, D, V, ok, rfl, l⟩, ⟨b, D, V, ok, rfl, r⟩⟩

end DerivedCost
end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
