module

public import Proofs.BeeKEM.Security.WavePoolTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open MeasureTheory IdealSecret

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}

abbrev Devices (D : Plans P W n h N Q) := ∀ z k, Code (D z k)

abbrev Certificate (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ D : Plans P W n h N Q, Devices D → Prop

variable {D : Plans P W n h N Q} (V : Devices D) (unit : Nat → Nat)

def Bounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → Limited (V z k) (p z)

def TimedH : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → KeyTime (hk (V z k)) (unit z+1) (b z)

def TimedE : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → EncTime (se (V z k)) (unit z+1) (b z)

def TimedO : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → OutTime (out (V z k)) (unit z+1) (b z)

variable {V unit} {p : Nat → Nat}

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : TimedH V unit ∧ TimedE V unit ∧ TimedO V unit := by
  have poly := (limit_poly ph pn pp).mul (pu.add (PolyBound.const 1))
  have law := fun z k pos ↦ time (budget z k pos) (unit z+1)
  exact ⟨⟨_, poly, fun z k pos ↦ (law z k pos).1⟩,
    ⟨_, poly, fun z k pos ↦ (law z k pos).2.1⟩,
    ⟨_, poly, fun z k pos ↦ (law z k pos).2.2⟩⟩

variable (cert : Certificate P W n h N Q) (unit : Nat → Nat)

def KeysAllowed (a : NikePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = left D ∧ TimedH V unit

def EncAllowed (a : SePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = right D ∧ TimedE V unit

def OutAllowed (a : Observers P n (PublicSide P W h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = terminal D ∧ TimedO V unit

structure Covers (fastH : NikePrograms P (Random P W n h N) → Prop)
    (fastE : SePrograms P (Random P W n h N) → Prop)
    (fastO : Observers P n (PublicSide P W h N) → Prop) : Prop where
  keys : ∀ a, KeysAllowed cert unit a → fastH a
  enc : ∀ a, EncAllowed cert unit a → fastE a
  root : ∀ a, OutAllowed cert unit a → fastO a

theorem covers : Covers cert unit (KeysAllowed cert unit) (EncAllowed cert unit)
    (OutAllowed cert unit) := ⟨fun _ x ↦ x, fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {fastO : Observers P n (PublicSide P W h N) → Prop}

theorem Covers.permitted (c : Covers cert unit fastH fastE fastO)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p) :
    fastH (left D) ∧ fastE (right D) ∧ fastO (terminal D) := by
  obtain ⟨a, b, g⟩ := timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.enc _ ⟨pq, ph, pn, pu, D, V, valid, rfl, b⟩,
    c.root _ ⟨pq, ph, pn, pu, D, V, valid, rfl, g⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] [∀ z, Countable (W z)]
    [∀ z, MeasurableSingletonClass (W z)] [∀ z, Countable (P z).PK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    {S : ∀ z, Path.Sources (P z) (W z)} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (n z)}

theorem Covers.small (c : Covers cert unit fastH fastE fastO)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p)
    (fixed : ∀ z x y, len z x = len z y)
    (same : ∀ z k, 1 ≤ k → ∀ i, (D z k i i true).encode = e z)
    (keys : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (root : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ publicSide (S z) (h z) (N z) (Q z)) fastO) :
    Small D S := by
  obtain ⟨a, b, g⟩ := c.permitted pq ph pn pp pu valid budget
  exact of_secure D S pn fixed same keys enc root a b g

end Proofs.BeeKEM.Security.Wave.Machine
