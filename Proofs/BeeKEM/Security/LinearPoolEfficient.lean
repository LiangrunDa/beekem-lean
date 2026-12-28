module

public import Proofs.BeeKEM.Security.LinearPoolTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Linear.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open Wave (Random PublicSide Observers OutputSecure batch publicSide)
open Wave.Machine (OutTime limit_poly)
open MeasureTheory IdealSecret

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}

abbrev Devices (D : Plans P W n h N Q) := ∀ z k, Code (D z k)
abbrev FinalDevices (F : Finals P W n h N Q) := ∀ z k, FinalCode (F z k)

abbrev Certificate (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ D : Plans P W n h N Q, Devices D → Prop

abbrev FinalCertificate (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ F : Finals P W n h N Q, FinalDevices F → Prop

variable {D : Plans P W n h N Q} {F : Finals P W n h N Q}
    (V : Devices D) (U : FinalDevices F) (unit : Nat → Nat)

def Bounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → Limited (V z k) (p z)

def FinalBounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → FinalLimited (U z k) (p z)

def TimedH : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → KeyTime (hk (V z k)) (unit z+1) (b z)

def TimedE : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → EncTime (se (V z k)) (unit z+1) (b z)

def TimedO : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → OutTime (out (U z k)) (unit z+1) (b z)

variable {V U unit} {p r : Nat → Nat}

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : TimedH V unit ∧ TimedE V unit := by
  have poly := (limit_poly ph pn pp).mul (pu.add (PolyBound.const 1))
  have law := fun z k pos ↦ time (budget z k pos) (unit z+1)
  exact ⟨⟨_, poly, fun z k pos ↦ (law z k pos).1⟩,
    ⟨_, poly, fun z k pos ↦ (law z k pos).2⟩⟩

theorem timed_out (ph : PolyBound h) (pn : PolyBound N) (pr : PolyBound r) (pu : PolyBound unit)
    (budget : FinalBounded U r) : TimedO U unit :=
  ⟨_, (limit_poly ph pn pr).mul (pu.add (PolyBound.const 1)),
    fun z k pos ↦ final_time (budget z k pos) (unit z+1)⟩

variable (cert : Certificate P W n h N Q) (finalCert : FinalCertificate P W n h N Q)
    (unit : Nat → Nat)

def KeysAllowed (a : NikePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = left D ∧ TimedH V unit

def EncAllowed (a : SePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = right D ∧ TimedE V unit

def OutAllowed (a : Observers P n (PublicSide P W h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ F : Finals P W n h N Q, ∃ U : FinalDevices F,
      finalCert F U ∧ a = terminal F ∧ TimedO U unit

structure Covers (fastH : NikePrograms P (Random P W n h N) → Prop)
    (fastE : SePrograms P (Random P W n h N) → Prop)
    (fastO : Observers P n (PublicSide P W h N) → Prop) : Prop where
  keys : ∀ a, KeysAllowed cert unit a → fastH a
  enc : ∀ a, EncAllowed cert unit a → fastE a
  root : ∀ a, OutAllowed finalCert unit a → fastO a

theorem covers : Covers cert finalCert unit (KeysAllowed cert unit) (EncAllowed cert unit)
    (OutAllowed finalCert unit) := ⟨fun _ x ↦ x, fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert finalCert unit} {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}
    {fastO : Observers P n (PublicSide P W h N) → Prop}

theorem Covers.permitted (c : Covers cert finalCert unit fastH fastE fastO)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound unit)
    (valid : cert D V) (term : finalCert F U) (budget : Bounded V p) (last : FinalBounded U r) :
    fastH (left D) ∧ fastE (right D) ∧ fastO (terminal F) := by
  obtain ⟨a, b⟩ := timed ph pn pp pu budget
  have g := timed_out ph pn pr pu last
  exact ⟨c.keys _ ⟨pq, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.enc _ ⟨pq, ph, pn, pu, D, V, valid, rfl, b⟩,
    c.root _ ⟨pq, ph, pn, pu, F, U, term, rfl, g⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] [∀ z, Countable (W z)]
    [∀ z, MeasurableSingletonClass (W z)] [∀ z, Countable (P z).PK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    {S : ∀ z, Path.Sources (P z) (W z)} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (n z)}

theorem Covers.small (c : Covers cert finalCert unit fastH fastE fastO)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound unit)
    (valid : cert D V) (term : finalCert F U) (budget : Bounded V p) (last : FinalBounded U r)
    (fixed : ∀ z x y, len z x = len z y)
    (same : ∀ z k, 1 ≤ k → ∀ i, (F z k i).encode = e z)
    (keys : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (enc : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a))
    (root : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ publicSide (S z) (h z) (N z) (Q z)) fastO) :
    Small D F S := by
  obtain ⟨a, b, g⟩ := c.permitted pq ph pn pp pr pu valid term budget last
  exact of_secure D F S pn fixed same keys enc root a b g

end Proofs.BeeKEM.Security.Linear.Machine
