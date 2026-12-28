module

public import Proofs.BeeKEM.Security.PhasePrivateTape
public import Proofs.BeeKEM.Security.OracleRandomBitsCapStable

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

inductive Issued {I : Type*} {V : I → Type*} {i : I} (v : V i) : ∀ j, V j → Prop where
  | same : Issued v i v

variable {P : Nat → Suite} {bits m q h L r p : Nat → Nat} {X : Nat → Type}

def slots (r L q : Nat → Nat) := fun z ↦ product (count r) L z * Wide.budget q z

theorem slots_short (pr : PolyBound r) (pq : PolyBound q) (pl : Lottery.Short L) :
    Lottery.Short (slots r L q) :=
  ((short pr).mul pl).mul (pq.add (PolyBound.const 1)).clog_two

variable (A : DrawCode r X)

def price (z : Nat) (i : Fin (count r z)) : Nat := 8*r z+2+(A z i).steps

theorem price_eq (z : Nat) (u : Bits (r z)) :
    price A z (rank (r z) u) = (read A z u).steps := by
  simp only [price,read,encode_steps,encode_value]

theorem price_fast (pr : PolyBound r) (ready : Fast A) :
    ∃ u, PolyBound u ∧ ∀ z i, price A z i ≤ u z := by
  obtain ⟨u,pu,fee⟩ := ready.read_steps pr
  refine ⟨u,pu,fun z i ↦ ?_⟩
  have le := fee z ((rank (r z)).symm i)
  rwa [← price_eq,Equiv.apply_symm_apply] at le

section Original

variable {D : Nat → Randomize.Original P bits m q h L}
    (V : ∀ i, Compile.Original.Devices (D i false))

def rawDevices : Compile.Original.Devices (Randomize.raw (count r) D false) :=
  fun z k ↦ rawCollect fun i : Fin (count r z) ↦ ⟨V i.val z k,price A z i⟩

def rawEntry (unit : Nat → Nat) : Atomic.Original.Entry P bits :=
  Atomic.Original.entry (m := m) (q := q) (h := h) (Q := slots r L q)
    (Issued (rawDevices A V)) unit

theorem raw_fast (pr : PolyBound r) (ready : Fast A)
    (inner : ∃ v, PolyBound v ∧ ∀ i, Compile.Original.Bounded (V i) v) :
    ∃ u, PolyBound u ∧ Compile.Original.Bounded (rawDevices A V) u := by
  obtain ⟨p,pp,fee⟩ := price_fast A pr ready
  obtain ⟨v,pv,bound⟩ := inner
  refine ⟨_,(pp.add pv).add (PolyBound.const 8),fun z k hk ↦ ?_⟩
  exact rawCollect_steps _ (fee z) (fun i ↦ bound i.val z k hk)

theorem raw_stable (cut : Nat → Nat → Nat)
    (stable : ∀ i z k, 1 ≤ k → D i false z k = D i false z (cut z k)) :
    RandomBits.Original.Stable (Issued (rawDevices A V)) cut := by
  rintro _ _ ⟨⟩ z k hk
  apply congrArg Phase.collect
  exact funext fun i ↦ stable i.val z k hk

end Original

section Tagged

variable {D : Nat → Randomize.Derived P bits m q h L}
    (V : ∀ i, Flex.Machine.Devices (D i false))

def flexDevices : Flex.Machine.Devices (Randomize.flex (count r) D false) :=
  fun z k ↦ flexCollect fun i : Fin (count r z) ↦ ⟨V i.val z k,price A z i⟩

def flexEntry (unit : Nat → Nat) : Atomic.Tagged.Entry P bits :=
  Atomic.Tagged.entry (m := m) (q := q) (h := h) (Q := slots r L q)
    (Issued (flexDevices A V)) unit

theorem flex_fast (pr : PolyBound r) (ready : Fast A)
    (inner : ∃ v, PolyBound v ∧ ∀ i, Flex.Machine.Bounded (V i) v) :
    ∃ u, PolyBound u ∧ Flex.Machine.Bounded (flexDevices A V) u := by
  obtain ⟨p,pp,fee⟩ := price_fast A pr ready
  obtain ⟨v,pv,bound⟩ := inner
  refine ⟨_,(pp.add pv).add (PolyBound.const 8),fun z k hk ↦ ?_⟩
  exact flexCollect_steps _ (fee z) (fun i ↦ bound i.val z k hk)

theorem flex_stable (cut : Nat → Nat → Nat)
    (stable : ∀ i z k, 1 ≤ k → D i false z k = D i false z (cut z k)) :
    RandomBits.Tagged.Stable (Issued (flexDevices A V)) cut := by
  rintro _ _ ⟨⟩ z k hk
  apply congrArg Phase.collect
  exact funext fun i ↦ stable i.val z k hk

end Tagged

end Proofs.BeeKEM.Security.Live.Phase.Private
