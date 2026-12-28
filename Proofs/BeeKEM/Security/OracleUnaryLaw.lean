module

public import Proofs.BeeKEM.Security.OracleUnaryMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

namespace Machine

variable {A X : Type} (M : Machine A X) {n w : Nat}

open Live.Wide.Select.Lottery.Retry (mean)

variable [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ]

theorem per_window (p : Program A) (le : p.width ≤ w) :
    let ν := (uniform w).prod μ
    signed (ν.prod ν) (fun b x ↦ M.bit b (M.combine p (x.1,x.2.1)).value x.2.2) =
      (p.gap μ M.bit)^2 := by
  rw [← trim_gap p le μ]
  exact square _ _ _ (M.combine_value p)

noncomputable def sampleLaw (n w : Nat) : Measure (Fin n × (Bits w × X) × Bits w) :=
  (finite (Fin n)).prod (((uniform w).prod μ).prod (uniform w))

omit [Countable X] [MeasurableSingletonClass X] in
theorem sample_law {G : Generator X} (ok : G.Law μ) (pos : 0 < n) (w : Nat) :
    (samples pos w G).Law (sampleLaw μ n w) :=
  Generator.law_both ⟨n,pos,fun i ↦ ⟨i,1⟩⟩ _ (μ := finite (Fin n)) (MeasurePreserving.id _)
    (Generator.law_both _ _ (Generator.law_both _ _ (bits_law w) ok) (bits_law w))

theorem signed_eq (v : Fin n → Program A) :
    signed ((sampleLaw μ n (budget v)).prod μ) (fun b s ↦
      M.bit b (M.prepare v s.1).value s.2) =
      mean (fun i ↦ ((v i).gap μ M.bit)^2) := by
  let w := budget v
  let ν := (uniform w).prod μ
  let a := finite (Fin n)
  let f := fun (b : Bool) (x : Fin n × (Bits w × X) × Bits w × X) ↦
    M.bit b (M.combine (v x.1) (x.2.1,x.2.2.1)).value x.2.2.2
  have move := ((MeasurePreserving.id a).prod (measurePreserving_prodAssoc ν (uniform w) μ)).comp
    (measurePreserving_prodAssoc a (ν.prod (uniform w)) μ)
  have eq : signed ((sampleLaw μ n (budget v)).prod μ)
      (fun b s ↦ M.bit b (M.prepare v s.1).value s.2) =
      signed (a.prod (ν.prod ν)) f := by
    have same (b : Bool) := move.measureReal_preimage
      (Set.to_countable {s | f b s = true}).measurableSet.nullMeasurableSet
    rw [signed,signed,← same true,← same false]
    rfl
  rw [eq,average]
  exact congrArg mean (funext fun i ↦ M.per_window μ (v i) (le_budget v i))

omit [Countable X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem paid_law {G : Generator X} (ok : G.Law μ) (f : X → Tick A) :
    (paid G f).Law μ := ok

theorem gap_formula (v : Fin n → Program A) (pos : 0 < n)
    {G : Generator X} (ok : G.Law μ) :
    (M.single v pos G).gap μ M.bit = weight (samples pos (budget v) G).width *
      |mean (fun i ↦ ((v i).gap μ M.bit)^2)| := by
  have paidLaw : (paid (samples pos (budget v) G) (M.prepare v)).Law
      (sampleLaw μ n (budget v)) :=
    paid_law _ (sample_law μ (G := G) ok pos (budget v)) (M.prepare v)
  let L := paid (samples pos (budget v) G) (M.prepare v)
  let f := fun s : Fin n × (Bits (budget v) × X) × Bits (budget v) ↦ (M.prepare v s).value
  exact (gap_eq L f _ μ paidLaw M.bit).trans
    (congrArg (fun t ↦ weight L.width * |t|) (M.signed_eq μ v))

theorem gap_bound (v : Fin n → Program A) (pos : 0 < n)
    {G : Generator X} (ok : G.Law μ) (i : Fin n) :
    ((v i).gap μ M.bit)^2 ≤ (n : ℝ) * (2 * (M.single v pos G).gap μ M.bit) := by
  rw [M.gap_formula μ v pos ok,← mul_assoc 2]
  exact (covered (fun j ↦ (v j).gap μ M.bit) i).trans
    (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (abs_nonneg _) (half (samples pos (budget v) G).pos))
      (Nat.cast_nonneg _))

end Machine

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
