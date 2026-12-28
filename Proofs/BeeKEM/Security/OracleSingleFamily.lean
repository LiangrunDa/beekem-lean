module

public import Proofs.BeeKEM.Security.OracleSingleLaw
public import Proofs.BeeKEM.Security.OracleSingleSampler

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Single

open MeasureTheory
open scoped ENNReal

variable {P : Nat → Suite} {W : Nat → Type} {q : Nat → Nat}

abbrev Programs (P : Nat → Suite) (W : Nat → Type) :=
  Averaging.Programs (fun z ↦ Program (P z) (W z))

def programs (C : Batch.SePrograms P W) (q : Nat → Nat) : Programs P W :=
  C.translate (fun z a ↦ compile a (q z))

def Fits (C : Batch.SePrograms P W) (q : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → (C z k).Allows (fun a ↦ a.count ≤ q z)

def Allowed (len : ∀ z, (P z).SK → Nat) (A : Programs P W) : Prop :=
  ∃ r, PolyBound r ∧ ∀ z k, 1 ≤ k → (A z k).Allows fun a ↦
    a.width ≤ r z ∧ a.budget ≤ r z ∧ a.Legal (len z)

def Permitted (fast : Programs P W → Prop) (C : Batch.SePrograms P W) : Prop :=
  ∃ q, PolyBound q ∧ Fits C q ∧ fast (programs C q)

variable {C : Batch.SePrograms P W} {len : ∀ z, (P z).SK → Nat} {fast : Programs P W → Prop}

theorem permitted (pq : PolyBound q) (fit : Fits C q) (run : fast (programs C q)) :
    Permitted fast C := ⟨q, pq, fit, run⟩

theorem allowed (pq : PolyBound q) (admissible : Batch.CPA.Admissible len C) :
    Allowed len (programs C q) := by
  obtain ⟨r, pr, ok⟩ := admissible
  refine ⟨_, pr.add pq, fun z k pos ↦ (ok z k pos).translate (fun a ↦ compile a (q z)) ?_⟩
  intro a ha
  exact ⟨ha.1.trans (Nat.le_add_right _ _), Nat.le_add_left _ _, legal a ha.2 (q z)⟩

variable [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : Batch.Sources P W)

noncomputable def game (z : Nat) (A : Program (P z) (W z)) (b : Bool) : ℝ :=
  prob (S.seed z) (S.pairs z) (S.symmetric z) (S.encryption z) A b

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem game_signed (z : Nat) (a : Batch.CPA (P z) (W z)) {r : Nat} (width : a.count ≤ r) :
    S.encryptionGame z a true - S.encryptionGame z a false =
      (r : ℝ) * (game S z (compile a r) true - game S z (compile a r) false) := by
  rw [← cipher_eq S z a true, ← cipher_eq S z a false]
  exact signed (S.seed z) (S.pairs z) (S.symmetric z) (S.encryption z) a width

theorem sampler_signed (fit : Fits C q) (z k : Nat) (pos : 1 ≤ k) :
    (C z k).prob (S.encryptionGame z) true - (C z k).prob (S.encryptionGame z) false =
      (q z : ℝ) * ((programs C q z k).prob (game S z) true -
        (programs C q z k).prob (game S z) false) :=
  (C z k).signed_factor (fun a ↦ compile a (q z)) (fit z k pos) (fun a h ↦ game_signed S z a h)

theorem sampler_gap (fit : Fits C q) (z k : Nat) (pos : 1 ≤ k) :
    (C z k).gap (S.encryptionGame z) = (q z : ℝ) * (programs C q z k).gap (game S z) :=
  (C z k).gap_factor (fun a ↦ compile a (q z)) (fit z k pos) (fun a h ↦ game_signed S z a h)

theorem small (pq : PolyBound q) (fit : Fits C q)
    (single : UniformSmall (fun z k ↦ ENNReal.ofReal ((programs C q z k).gap (game S z)))) :
    UniformSmall (fun z k ↦ ENNReal.ofReal ((C z k).gap (S.encryptionGame z))) := by
  refine (single.mul_poly pq).mono fun z k pos ↦ ?_
  rw [sampler_gap S fit z k pos, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem from_single
    (secure : Averaging.Secure (game S) (fun a ↦ fast a ∧ Allowed S.length a)) :
    Averaging.Secure S.encryptionGame
      (fun C ↦ Permitted fast C ∧ Batch.CPA.Admissible S.length C) := by
  rintro A ⟨⟨r, pr, fit, run⟩, legalA⟩
  exact small S pr fit (secure _ ⟨run, allowed pr legalA⟩)

end Proofs.BeeKEM.Security.Oracle.Single
