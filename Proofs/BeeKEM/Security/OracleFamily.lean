module

public import Proofs.BeeKEM.Security.OracleLaw
public import Proofs.BeeKEM.Security.OracleMap

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Nat → Suite} {W : Nat → Type}

abbrev KeyPrograms (P : Nat → Suite) (W : Nat → Type) :=
  Averaging.Programs (fun z ↦ KeyProgram (P z) (W z))

abbrev CipherPrograms (P : Nat → Suite) (W : Nat → Type) :=
  Averaging.Programs (fun z ↦ CipherProgram (P z) (W z))

def keyPrograms (B : Batch.NikePrograms P W) : KeyPrograms P W :=
  B.translate (fun _ ↦ compileKey)

def cipherPrograms (C : Batch.SePrograms P W) : CipherPrograms P W :=
  C.translate (fun _ ↦ compileCipher)

def KeyAllowed (a : KeyPrograms P W) : Prop :=
  ∃ r, PolyBound r ∧ ∀ z k, 1 ≤ k →
    (a z k).Allows (fun p ↦ p.width ≤ r z ∧ p.Legal ∧
      ∀ w coins ans, ((p.start w coins).run ans).1.length ≤ 2*r z + 1)

def CipherAllowed (len : ∀ z, (P z).SK → Nat) (a : CipherPrograms P W) : Prop :=
  ∃ r, PolyBound r ∧ ∀ z k, 1 ≤ k →
    (a z k).Allows (fun p ↦ p.width ≤ r z ∧ p.Legal (len z) ∧
      ∀ w pub ans, ((p.start w pub).run ans).1.length ≤ r z)

theorem key_allowed {B : Batch.NikePrograms P W} (h : Batch.HKR.Admissible B) :
    KeyAllowed (keyPrograms B) := by
  obtain ⟨r, poly, fit⟩ := h
  refine ⟨r,poly, fun z k hk ↦ (fit z k hk).translate compileKey ?_⟩
  intro p hp
  refine ⟨hp, key_legal p, fun w coins ans ↦ ?_⟩
  erw [key_calls p w coins ans]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ hp)

theorem cipher_allowed {C : Batch.SePrograms P W} {len : ∀ z, (P z).SK → Nat}
    (h : Batch.CPA.Admissible len C) : CipherAllowed len (cipherPrograms C) := by
  obtain ⟨r, poly, fit⟩ := h
  refine ⟨r,poly, fun z k hk ↦ (fit z k hk).translate compileCipher ?_⟩
  intro p hp
  refine ⟨hp.1, cipher_legal p hp.2, fun w pub ans ↦ ?_⟩
  erw [cipher_calls p w pub ans]
  exact hp.1

variable [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).PK]
    [∀ z, MeasurableSpace (P z).SK] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : Batch.Sources P W)

noncomputable def keyGame (z : Nat) (B : KeyProgram (P z) (W z)) (b : Bool) : ℝ :=
  (keyLaw (S.seed z) (S.pairs z) (S.symmetric z) (S.encryption z) B.width).real
    {t | B.play b t = true}

noncomputable def cipherGame (z : Nat) (C : CipherProgram (P z) (W z)) (b : Bool) : ℝ :=
  (cipherLaw (S.seed z) (S.pairs z) (S.symmetric z) (S.encryption z) C.width).real
    {t | C.play b t = true}

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem key_eq (z : Nat) (B : Batch.HKR (P z) (W z)) (b : Bool) :
    keyGame S z (compileKey B) b = S.nikeGame z B b := by
  let E := {t | (compileKey B).play b t = true}
  have eq : toKey ⁻¹' E = {t | B.run b t = true} := by
    ext t
    exact iff_of_eq (congrArg (· = true) (((compileKey B).project b t).trans (key_run B b t)))
  have law := toKey_preserving (P := P z) (S.seed z) (S.pairs z)
    (S.symmetric z) (S.encryption z) (compileKey B).width
  have out := law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet
  rw [eq] at out
  exact out.symm

omit [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem cipher_eq (z : Nat) (C : Batch.CPA (P z) (W z)) (b : Bool) :
    cipherGame S z (compileCipher C) b = S.encryptionGame z C b := by
  let E := {t | (compileCipher C).play b t = true}
  have eq : toCipher ⁻¹' E = {t | C.run b t = true} := by
    ext t
    exact iff_of_eq (congrArg (· = true) (((compileCipher C).project b t).trans (cipher_run C b t)))
  have law := toCipher_preserving (P := P z) (S.seed z) (S.pairs z)
    (S.symmetric z) (S.encryption z) (compileCipher C).width
  have out := law.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet
  rw [eq] at out
  exact out.symm

theorem from_keys {fast : KeyPrograms P W → Prop}
    (secure : Averaging.Secure (keyGame S) (fun a ↦ fast a ∧ KeyAllowed a)) :
    Averaging.Secure S.nikeGame
      (fun a ↦ fast (keyPrograms a) ∧ Batch.HKR.Admissible a) :=
  secure.of_translate (fun _ ↦ compileKey) (key_eq S) fun _ h ↦ ⟨h.1,key_allowed h.2⟩

omit [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK] in
theorem from_ciphers {fast : CipherPrograms P W → Prop}
    (secure : Averaging.Secure (cipherGame S)
      (fun a ↦ fast a ∧ CipherAllowed S.length a)) :
    Averaging.Secure S.encryptionGame
      (fun a ↦ fast (cipherPrograms a) ∧ Batch.CPA.Admissible S.length a) :=
  secure.of_translate (fun _ ↦ compileCipher) (cipher_eq S) fun _ h ↦ ⟨h.1,cipher_allowed h.2⟩

end Proofs.BeeKEM.Security.Oracle
