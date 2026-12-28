module

public import Proofs.BeeKEM.Security.OracleOneKeyRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.OneKey

open MeasureTheory
open scoped ENNReal

variable {P : Nat → Suite} {W : Nat → Type} {q : Nat → Nat}

abbrev Programs (P : Nat → Suite) (W : Nat → Type) :=
  Averaging.Programs (fun z ↦ Program (P z) (W z))

def programs (C : Batch.NikePrograms P W) (q : Nat → Nat) : Programs P W :=
  C.translate (fun z a ↦ compile a (q z))

def Fits (C : Batch.NikePrograms P W) (q : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → (C z k).Allows (fun a ↦ a.count ≤ q z)

def Allowed (A : Programs P W) : Prop :=
  ∃ r, PolyBound r ∧ ∀ z k, 1 ≤ k → (A z k).Allows fun a ↦
    a.width ≤ r z ∧ a.budget ≤ r z

def Permitted (fast : Programs P W → Prop) (C : Batch.NikePrograms P W) : Prop :=
  ∃ q, PolyBound q ∧ Fits C q ∧ fast (programs C q)

variable {C : Batch.NikePrograms P W} {fast : Programs P W → Prop}

theorem permitted (pq : PolyBound q) (fit : Fits C q) (run : fast (programs C q)) :
    Permitted fast C := ⟨q, pq, fit, run⟩

theorem allowed (pq : PolyBound q) (admissible : Batch.HKR.Admissible C) :
    Allowed (programs C q) := by
  obtain ⟨r, pr, ok⟩ := admissible
  refine ⟨_, pr.add pq, fun z k pos ↦ (ok z k pos).translate (fun a ↦ compile a (q z)) ?_⟩
  intro a ha
  exact ⟨ha.trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩

variable [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : Batch.Sources P W)

noncomputable def game (z : Nat) (A : Program (P z) (W z)) (b : Bool) : ℝ :=
  prob (S.seed z) (S.pairs z) (S.symmetric z) (S.encryption z) A b

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

variable {K : ∀ z, Keys (P z)} (pair : ∀ z, ∀ᵐ a ∂S.pairs z, (K z).sk a.1 = a.2)

include pair

theorem game_signed (z : Nat) (a : Batch.HKR (P z) (W z)) {r : Nat} (width : a.count ≤ r) :
    S.nikeGame z a true - S.nikeGame z a false =
      (r : ℝ) * (game S z (compile a r) true - game S z (compile a r) false) := by
  exact signed (S.seed z) (S.pairs z) (S.symmetric z) (S.encryption z) a (pair z) width

theorem sampler_signed (fit : Fits C q) (z k : Nat) (pos : 1 ≤ k) :
    (C z k).prob (S.nikeGame z) true - (C z k).prob (S.nikeGame z) false =
      (q z : ℝ) * ((programs C q z k).prob (game S z) true -
        (programs C q z k).prob (game S z) false) :=
  (C z k).signed_factor (fun a ↦ compile a (q z)) (fit z k pos) (fun a h ↦ game_signed S pair z a h)

theorem sampler_gap (fit : Fits C q) (z k : Nat) (pos : 1 ≤ k) :
    (C z k).gap (S.nikeGame z) = (q z : ℝ) * (programs C q z k).gap (game S z) :=
  (C z k).gap_factor (fun a ↦ compile a (q z)) (fit z k pos) (fun a h ↦ game_signed S pair z a h)

theorem small (pq : PolyBound q) (fit : Fits C q)
    (single : UniformSmall (fun z k ↦ ENNReal.ofReal ((programs C q z k).gap (game S z)))) :
    UniformSmall (fun z k ↦ ENNReal.ofReal ((C z k).gap (S.nikeGame z))) := by
  refine (single.mul_poly pq).mono fun z k pos ↦ ?_
  rw [sampler_gap S pair fit z k pos, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem from_single
    (secure : Averaging.Secure (game S) (fun a ↦ fast a ∧ Allowed a)) :
    Averaging.Secure S.nikeGame
      (fun C ↦ Permitted fast C ∧ Batch.HKR.Admissible C) := by
  rintro A ⟨⟨r, pr, fit, run⟩, legalA⟩
  exact small S pair pr fit (secure _ ⟨run, allowed pr legalA⟩)

end Proofs.BeeKEM.Security.Oracle.OneKey
