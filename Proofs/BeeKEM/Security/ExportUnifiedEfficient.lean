module

public import Proofs.BeeKEM.Security.ExportUnifiedCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Export.Unified.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open Linear.Machine (Devices FinalDevices Bounded FinalBounded Certificate
  EncAllowed timed)
open Export.Machine (FinalCertificate)
open MeasureTheory IdealSecret

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q : Nat → Nat}

variable {D : Linear.Plans P W n h N Q} {F : Linear.Finals P W n h N Q}
    {V : Devices D} (U : FinalDevices F) (enc : ∀ z, (P z).DK → Bits (n z)) (unit : Nat → Nat)

def Timed : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → KeyTime (hk (U z k) (enc z)) (unit z+1) (b z)

variable {U unit} {p r : Nat → Nat}

theorem timed_out (ph : PolyBound h) (pn : PolyBound N) (pr : PolyBound r) (pu : PolyBound unit)
    (budget : FinalBounded U r) : Timed U enc unit :=
  ⟨_, (limit_poly ph pn pr).mul (pu.add (PolyBound.const 1)),
    fun z k pos ↦ time (enc z) (budget z k pos) (unit z+1)⟩

variable (cert : Certificate P W n h N Q) (finalCert : FinalCertificate P W n h N Q)
    (unit : Nat → Nat)

def OutAllowed (a : NikePrograms P (Wave.Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ F : Linear.Finals P W n h N Q, ∃ U : FinalDevices F, ∃ enc,
      finalCert F U enc ∧ a = terminal F enc ∧ Timed U enc unit

def KeysAllowed (a : NikePrograms P (Wave.Random P W n h N)) : Prop :=
  Linear.Machine.KeysAllowed cert unit a ∨ OutAllowed finalCert unit a

structure Covers (fastH : NikePrograms P (Wave.Random P W n h N) → Prop)
    (fastE : SePrograms P (Wave.Random P W n h N) → Prop) : Prop where
  keys : ∀ a, KeysAllowed cert finalCert unit a → fastH a
  cipher : ∀ a, EncAllowed cert unit a → fastE a

theorem covers : Covers cert finalCert unit (KeysAllowed cert finalCert unit)
    (EncAllowed cert unit) := ⟨fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert finalCert unit enc} {fastH : NikePrograms P (Wave.Random P W n h N) → Prop}
    {fastE : SePrograms P (Wave.Random P W n h N) → Prop}

theorem Covers.permitted (c : Covers cert finalCert unit fastH fastE)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound unit)
    (valid : cert D V) (term : finalCert F U enc) (budget : Bounded V p)
    (last : FinalBounded U r) :
    fastH (Linear.left D) ∧ fastE (Linear.right D) ∧ fastH (terminal F enc) := by
  obtain ⟨a, b⟩ := timed ph pn pp pu budget
  have g := timed_out enc ph pn pr pu last
  exact ⟨c.keys _ (.inl ⟨pq, ph, pn, pu, D, V, valid, rfl, a⟩),
    c.cipher _ ⟨pq, ph, pn, pu, D, V, valid, rfl, b⟩,
    c.keys _ (.inr ⟨pq, ph, pn, pu, F, U, enc, term, rfl, g⟩)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]
    {S : ∀ z, Path.Sources (P z) (W z)} {len : ∀ z, (P z).SK → Nat}

theorem Covers.small (c : Covers cert finalCert unit fastH fastE)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound unit)
    (valid : cert D V) (term : finalCert F U enc) (budget : Bounded V p)
    (last : FinalBounded U r) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (law : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (n z)))
    (keys : Averaging.Secure (Wave.batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (cipher : Averaging.Secure (Wave.batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a)) :
    Small D F S enc := by
  obtain ⟨a, b, g⟩ := c.permitted pq ph pn pp pr pu valid term budget last
  exact of_secure D F S enc pn fixed root law keys cipher a b g

end Proofs.BeeKEM.Security.Export.Unified.Machine
