module

public import Proofs.BeeKEM.Security.OracleKeyRun
public import Proofs.BeeKEM.Security.OracleCipher

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle

open MeasureTheory
open scoped ENNReal

variable {P : Suite} {W : Type} {r : Nat}

abbrev KeySample (P : Suite) (W : Type) (r : Nat) :=
  (W × (Fin r → P.Coins)) × (Batch.Pair P × (Fin r → Batch.Pair P)) × (Fin r → P.DK)

abbrev CipherSample (P : Suite) (W : Type) (r : Nat) :=
  (W × (P.PK × (Fin r → P.PK))) × (Fin r → P.DK) × (Fin r → P.Coins)

def toKey (t : Batch.Tape P W r) : KeySample P W r :=
  ((t.1,t.2.2.2),t.2.1,t.2.2.1)

def toCipher (t : Batch.Tape P W r) : CipherSample P W r :=
  ((t.1,(Batch.view t).focus,(Batch.view t).peer),t.2.2)

def keyOracle (regs : Batch.Pair P × (Fin r → Batch.Pair P)) (ideal : Fin r → P.DK)
    (b : Bool) : ∀ q : KeyQuestion r, KeyReply P q
  | .enroll u => (u.elim regs.1 regs.2).1
  | .test i u v =>
    if b then P.share (v.elim regs.1 regs.2).1 (u.elim regs.1 regs.2).2 else ideal i

def KeyProgram.play (B : KeyProgram P W) (b : Bool) (t : KeySample P W B.width) : Bool :=
  ((B.start t.1.1 t.1.2).run (keyOracle t.2.1 t.2.2 b)).2

def cipherOracle (keys : Fin r → P.DK) (coins : Fin r → P.Coins) (b : Bool)
    (q : CipherQuestion P r) : P.CT :=
  P.enc (keys q.user) (if b then q.left else q.right) (coins q.user)

def CipherProgram.play (C : CipherProgram P W) (b : Bool) (t : CipherSample P W C.width) : Bool :=
  ((C.start t.1.1 ⟨t.1.2.1,t.1.2.2⟩).run (cipherOracle t.2.1 t.2.2 b)).2

theorem KeyProgram.project (B : KeyProgram P W) (b : Bool) (t : Batch.Tape P W B.width) :
    B.play b (toKey t) = B.run b t := by
  have eq : keyOracle t.2.1 t.2.2.1 b = keyAnswer t b := by
    funext q
    cases q with
    | enroll u => cases u <;> rfl
    | test i u v => cases u <;> cases v <;> rfl
  simp only [play, toKey, eq, run]

theorem CipherProgram.project (C : CipherProgram P W) (b : Bool)
    (t : Batch.Tape P W C.width) : C.play b (toCipher t) = C.run b t := rfl

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (ρ : Measure W) (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def keyLaw (r : Nat) : Measure (KeySample P W r) :=
  (ρ.prod (Measure.pi fun _ : Fin r ↦ enc)).prod
    ((kg.prod (Measure.pi fun _ : Fin r ↦ kg)).prod (Measure.pi fun _ : Fin r ↦ dk))

noncomputable def cipherLaw (r : Nat) : Measure (CipherSample P W r) :=
  (ρ.prod ((kg.map Prod.fst).prod (Measure.pi fun _ : Fin r ↦ kg.map Prod.fst))).prod
    ((Measure.pi fun _ : Fin r ↦ dk).prod (Measure.pi fun _ : Fin r ↦ enc))

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg] [IsProbabilityMeasure dk]
    [IsProbabilityMeasure enc]

theorem toKey_preserving (r : Nat) :
    MeasurePreserving toKey (Batch.law (P := P) ρ kg dk enc r) (keyLaw ρ kg dk enc r) := by
  let a := kg.prod (Measure.pi fun _ : Fin r ↦ kg)
  let s := Measure.pi fun _ : Fin r ↦ dk
  let c := Measure.pi fun _ : Fin r ↦ enc
  exact ((measurePreserving_prodAssoc ρ c (a.prod s)).symm _).comp
    ((MeasurePreserving.id ρ).prod
      (Measure.measurePreserving_swap.comp ((measurePreserving_prodAssoc a s c).symm _)))

theorem toCipher_preserving (r : Nat) :
    MeasurePreserving toCipher (Batch.law (P := P) ρ kg dk enc r) (cipherLaw ρ kg dk enc r) := by
  let a := kg.prod (Measure.pi fun _ : Fin r ↦ kg)
  let s := Measure.pi fun _ : Fin r ↦ dk
  let c := Measure.pi fun _ : Fin r ↦ enc
  have pk : MeasurePreserving Prod.fst kg (kg.map Prod.fst) := ⟨measurable_fst, rfl⟩
  have pub := pk.prod (measurePreserving_pi (fun _ : Fin r ↦ kg)
    (fun _ ↦ kg.map Prod.fst) (f := fun _ ↦ Prod.fst) (fun _ ↦ pk))
  exact (((MeasurePreserving.id ρ).prod pub).prod (MeasurePreserving.id (s.prod c))).comp
    ((measurePreserving_prodAssoc ρ a (s.prod c)).symm _)

end Proofs.BeeKEM.Security.Oracle
