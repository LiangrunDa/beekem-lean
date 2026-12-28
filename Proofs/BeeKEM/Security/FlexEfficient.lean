module

public import Proofs.BeeKEM.Security.FlexMachineLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Flex.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open MeasureTheory
open Wave.Machine (receive)

def limit (h N p : Nat) := common h N p + setup h N + 9

theorem limit_poly {h N p : Nat → Nat} (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) :
    PolyBound (fun z ↦ limit (h z) (N z) (p z)) :=
  let d := (PolyBound.const 6).add (ph.mul ((PolyBound.const 2).add ((PolyBound.const 2).mul pn)))
  ((common_poly ph pn pp).add (((PolyBound.const 3).mul d).add (PolyBound.const 32))).add
    (PolyBound.const 9)

section Input

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q} {V : Code D}

theorem hk_steps (budget : Limited V p) (a : Address) (s : Private P W n h N)
    (y : Public P (N+1)) (coins : Fin (N+1) → P.Coins) (keys : Fin (N+1) → P.DK) :
    (hk V a s y coins keys).steps ≤ limit h N p := by
  rw [hk, limit]
  cases target Q h a with
  | none =>
    change 12 ≤ _
    unfold setup
    omega
  | some t =>
    exact (Nat.add_le_add_right
      (hkr_steps t.layer s (budget t.index t.branch) y coins keys) _).trans (Nat.le_add_right _ 9)

theorem se_steps (budget : Limited V p) (a : Address) (s : Private P W n h N)
    (y : Public P N) (send : P.SK → P.SK → Fin N → P.CT) :
    (receive (se V a s y) send).steps ≤ limit h N p := by
  rw [se, limit]
  cases target Q h a with
  | none =>
    change 12 ≤ _
    unfold setup
    omega
  | some t =>
    have bound := cpa_steps t.layer s y (budget t.index t.branch)
      (send ((D t.index t.branch).above t.layer s y).2 (D t.index t.branch).fill)
    simp only [receive, messages]
    omega

def KeyTime (B : KeyCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ a s y coins keys, (B a s y coins keys).steps * unit ≤ bound

def EncTime (B : EncCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ a s y send, (receive (B a s y) send).steps * unit ≤ bound

theorem time (budget : Limited V p) (unit : Nat) :
    KeyTime (hk V) unit (limit h N p * unit) ∧
    EncTime (se V) unit (limit h N p * unit) :=
  ⟨fun _ _ _ _ _ ↦ Nat.mul_le_mul_right _ (hk_steps budget _ _ _ _ _),
   fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (se_steps budget _ _ _ _)⟩

end Input

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q p : Nat → Nat}

abbrev Devices (D : Plans P W n h N Q) := ∀ z k, Code (D z k)

abbrev Certificate (P : Nat → Suite) (W : Nat → Type) (n h N Q : Nat → Nat) :=
  ∀ D : Plans P W n h N Q, Devices D → Prop

variable {D : Plans P W n h N Q} (V : Devices D) (unit : Nat → Nat)

def Bounded (p : Nat → Nat) : Prop := ∀ z k, 1 ≤ k → Limited (V z k) (p z)

def TimedH : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → KeyTime (hk (V z k)) (unit z+1) (b z)

def TimedE : Prop :=
  ∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → EncTime (se (V z k)) (unit z+1) (b z)

variable {V unit}

theorem timed (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) : TimedH V unit ∧ TimedE V unit := by
  have poly := (limit_poly ph pn pp).mul (pu.add (PolyBound.const 1))
  have law := fun z k pos ↦ time (budget z k pos) (unit z+1)
  exact ⟨⟨_, poly, fun z k pos ↦ (law z k pos).1⟩,
    ⟨_, poly, fun z k pos ↦ (law z k pos).2⟩⟩

variable (cert : Certificate P W n h N Q) (unit : Nat → Nat)

def KeysAllowed (a : NikePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = left D ∧ TimedH V unit

def EncAllowed (a : SePrograms P (Random P W n h N)) : Prop :=
  PolyBound Q ∧ PolyBound h ∧ PolyBound N ∧ PolyBound unit ∧
    ∃ D : Plans P W n h N Q, ∃ V : Devices D, cert D V ∧ a = right D ∧ TimedE V unit

structure Covers (fastH : NikePrograms P (Random P W n h N) → Prop)
    (fastE : SePrograms P (Random P W n h N) → Prop) : Prop where
  keys : ∀ a, KeysAllowed cert unit a → fastH a
  cipher : ∀ a, EncAllowed cert unit a → fastE a

theorem covers : Covers cert unit (KeysAllowed cert unit) (EncAllowed cert unit) :=
  ⟨fun _ x ↦ x, fun _ x ↦ x⟩

variable {cert unit} {fastH : NikePrograms P (Random P W n h N) → Prop}
    {fastE : SePrograms P (Random P W n h N) → Prop}

theorem Covers.permitted (c : Covers cert unit fastH fastE)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p) :
    fastH (left D) ∧ fastE (right D) := by
  obtain ⟨a, b⟩ := timed ph pn pp pu budget
  exact ⟨c.keys _ ⟨pq, ph, pn, pu, D, V, valid, rfl, a⟩,
    c.cipher _ ⟨pq, ph, pn, pu, D, V, valid, rfl, b⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Path.Sources (P z) (W z)} {len : ∀ z, (P z).SK → Nat}

theorem Covers.small (c : Covers cert unit fastH fastE)
    (pq : PolyBound Q) (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) (pu : PolyBound unit) (valid : cert D V) (budget : Bounded V p)
    (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (keys : Averaging.Secure (batch S n h N len).nikeGame
      (fun a ↦ fastH a ∧ HKR.Admissible a))
    (cipher : Averaging.Secure (batch S n h N len).encryptionGame
      (fun a ↦ fastE a ∧ CPA.Admissible len a)) :
    Small D S := by
  obtain ⟨a, b⟩ := c.permitted pq ph pn pp pu valid budget
  exact of_secure D S pn fixed root keys cipher a b

end Proofs.BeeKEM.Security.Flex.Machine
