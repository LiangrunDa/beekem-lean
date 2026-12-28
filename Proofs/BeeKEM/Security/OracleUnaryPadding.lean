module

public import Proofs.BeeKEM.Security.OracleRandomBitsTape
public import Proofs.BeeKEM.Security.OracleRandomBitsGame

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

open Live.Wide.Select.Lottery.AddressSampler (finite_prod)
open Cost.Path (table table_value table_steps)
open Live.Wide.Select.Meter.Log (fillBound fill_poly)

variable {A X : Type} {u w : Nat}

def take (n : Nat) (v : Bits w) : Bits n :=
  fun i ↦ if h : i.val < w then v ⟨_,h⟩ else false

theorem preserve {n : Nat} (le : n ≤ w) : MeasurePreserving (take n) (uniform w) (uniform n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  let e : Bits (n+m) ≃ Bits n × Bits m :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Bool)
  have eq : take n = Prod.fst ∘ e := by
    funext x i
    rw [take,dite_eq_left (i.isLt.trans_le le)]
    rfl
  have h := finite_preserving e
  rw [← finite_prod] at h
  rw [eq]
  exact (measurePreserving_fst (ν := uniform m)).comp h

def pull (p : Program A) (v : Bits w) : Tick (Option A) :=
  let t := table (fun i : Fin p.width ↦ (⟨take p.width v i,5⟩ : Tick Bool))
  let a := p.read t.value
  ⟨a.value,t.steps + a.steps + 2⟩

theorem pull_value (p : Program A) (v : Bits w) :
    (pull p v).value = (p.read (take p.width v)).value := by
  simp only [pull,table_value]

theorem pull_steps (p : Program A) (v : Bits w) :
    (pull p v).steps ≤ fillBound p.width 5 + (p.read (take p.width v)).steps + 2 := by
  simp only [pull,table_value]
  unfold fillBound
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  exact table_steps fun _ ↦ le_rfl

def budget (p : Fin u → Program A) : Nat := Finset.univ.sup fun i ↦ (p i).width

theorem le_budget (p : Fin u → Program A) (i : Fin u) : (p i).width ≤ budget p :=
  Finset.le_sup (f := fun i ↦ (p i).width) (Finset.mem_univ i)

theorem budget_le (p : Fin u → Program A) (limit : ∀ i, (p i).width ≤ w) : budget p ≤ w :=
  Finset.sup_le fun i _ ↦ limit i

variable [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

theorem trim_gap (p : Program A) (le : p.width ≤ w) (μ : Measure X)
    [IsProbabilityMeasure μ] (f : Bool → A → X → Bool) :
    Atomic.gap ((uniform w).prod μ) (fun b x ↦ p.run (f b) (take p.width x.1,x.2)) =
      p.gap μ f := by
  have mp := (preserve le).prod (MeasurePreserving.id μ)
  have eq (b : Bool) := mp.measureReal_preimage
    (Set.to_countable {x | p.run (f b) x = true}).measurableSet.nullMeasurableSet
  rw [Program.gap, Atomic.gap,Atomic.gap,← eq true,← eq false]
  rfl

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
