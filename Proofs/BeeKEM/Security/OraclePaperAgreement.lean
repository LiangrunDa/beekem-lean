module

public import Proofs.BeeKEM.Security.OraclePaperAdapter

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

variable {Q X : Type} {Y : Q → Type} {P : Suite} {n r : Nat}

section Player

variable [MeasurableSpace X] (p : Program (Tree Q Y))
    (o : Bool → X → ∀ q, Y q) (μ : Measure X)

def result (b : Bool) (t : Bits p.width × X) := interact p (o b t.2) t.1

noncomputable def gap : ℝ := Atomic.gap ((uniform p.width).prod μ) (result p o)

noncomputable def wins (b : Bool) : ℝ :=
  ((uniform p.width).prod μ).real {t | result p o b t = b}

noncomputable def victory : ℝ := (wins p o μ true + wins p o μ false) / 2

noncomputable def advantage : ℝ := |victory p o μ - 1/2|

theorem twice [IsProbabilityMeasure μ]
    (meas : MeasurableSet {t | result p o false t = true}) :
    2 * advantage p o μ = gap p o μ := by
  have eq : {t | result p o false t = false} = {t | result p o false t = true}ᶜ := by
    ext t
    simp
  rw [advantage,victory,wins,wins,eq,probReal_compl_eq_one_sub meas,gap,Atomic.gap,
    ← abs_of_pos (zero_lt_two : (0 : ℝ) < 2),← abs_mul,abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  congr 1
  ring

end Player

section Transport

variable {A X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    (p : Program A) (f : A → Tree Q Y)
    (o : Bool → X → ∀ q, Y q) (a : Bool → A → X' → Bool)
    (e : X ≃ᵐ X') (μ : Measure X) (ν : Measure X')
    [IsProbabilityMeasure μ]

theorem transport (law : MeasurePreserving e μ ν)
    (eq : ∀ c b x, ((f c).run (o b x)).2.value = a b c (e x)) :
    gap (adapt f p) o μ = p.gap ν a := by
  let g := (MeasurableEquiv.refl (Bits p.width)).prodCongr e
  have mp : MeasurePreserving g ((uniform p.width).prod μ) ((uniform p.width).prod ν) :=
    (MeasurePreserving.id _).prod law
  have each (b : Bool) :
      ((uniform p.width).prod μ).real {x | result (adapt f p) o b x = true} =
      ((uniform p.width).prod ν).real {x | p.run (a b) x = true} := by
    simp only [measureReal_def]
    rw [← mp.measure_preimage_emb g.measurableEmbedding]
    congr 2
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,result,adapt_run]
    change p.run _ (x.1,()) = true ↔ p.run _ (x.1,e x.2) = true
    simp only [Program.run]
    cases (p.read x.1).value <;> simp [eq]
  exact congrArg abs (congrArg₂ (· - ·) (each true) (each false))

end Transport

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (kg : Measure (Batch.Pair P)) (dk : Measure P.DK) (coins : Measure P.Coins)

noncomputable def kgLaw (n r : Nat) : Measure (KeyTape P n r) :=
  (Measure.pi fun _ : Fin n ↦ kg).prod (Measure.pi fun _ : Fin r ↦ dk)

noncomputable def encLaw (n r : Nat) : Measure (CipherTape P n r) :=
  (Measure.pi fun _ : Fin n ↦ dk).prod (Measure.pi fun _ : Fin r ↦ coins)

variable [IsProbabilityMeasure kg] [IsProbabilityMeasure dk] [IsProbabilityMeasure coins]

instance kg_prob : IsProbabilityMeasure (kgLaw kg dk n r) := by
  unfold kgLaw
  infer_instance

instance enc_prob : IsProbabilityMeasure (encLaw (P := P) dk coins n r) := by
  unfold encLaw
  infer_instance

omit [MeasurableSpace P.Coins] in
theorem hk_gap (p : Program (Key P)) :
    gap (enroll p) hkAnswer (kgLaw kg dk 2 1) = RandomBits.keyGap kg dk p := by
  let e := (MeasurableEquiv.piFinTwo fun _ ↦ Batch.Pair P).prodCongr
    (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ P.DK)
  have law : MeasurePreserving e (kgLaw kg dk 2 1) ((kg.prod kg).prod dk) :=
    (measurePreserving_piFinTwo (fun _ ↦ kg)).prod (measurePreserving_piUnique (fun _ ↦ dk))
  apply transport p hk hkAnswer (fun b c x ↦ (c (OneKey.Meter.challenge b x)).value)
    e _ _ law
  intro c b x
  rw [hk_run]
  rfl

omit [MeasurableSpace P.PK] [MeasurableSpace P.SK] in
theorem cpa_gap (p : Program (Cipher P)) :
    gap (encrypt p) cpaAnswer (encLaw (P := P) dk coins 1 1) =
      RandomBits.cipherGap (P := P) dk coins p := by
  let e := (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ P.DK).prodCongr
    (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ P.Coins)
  have law : MeasurePreserving e (encLaw (P := P) dk coins 1 1) (dk.prod coins) :=
    (measurePreserving_piUnique (fun _ ↦ dk)).prod (measurePreserving_piUnique (fun _ ↦ coins))
  apply transport p cpa cpaAnswer
    (fun b c x ↦ (Single.Meter.serve c (Single.Meter.challenge b x.1 x.2)).value) e _ _ law
  intro c b x
  rw [cpa_run]
  rfl

end Proofs.BeeKEM.Security.Oracle.Paper
