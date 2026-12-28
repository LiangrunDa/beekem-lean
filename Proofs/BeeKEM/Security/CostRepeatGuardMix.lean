module

public import Proofs.BeeKEM.Security.CostRepeatGuard
public import Proofs.BeeKEM.Security.GuardAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open MeasureTheory Live
open _root_.Proofs.BeeKEM.Security.Live.Repeated
open scoped ENNReal

variable {q : Nat} {X : Slot q → Type}

abbrev Triple (X : Slot q → Type) := Choice (fun i ↦ Slot q × X i)

abbrev Code (X : Slot q → Type) := ∀ i, Bool → Earlier i → X i → Tick Bool

def select (f : Code X) (x : Triple X) : Tick Bool :=
  if h : x.2.2.1.val < x.1.val + 1 then
    let out := f x.1 x.2.1 ⟨x.2.2.1.val, h⟩ x.2.2.2
    ⟨out.value, out.steps + 5⟩
  else ⟨false, 5⟩

theorem select_steps {f : Code X} {bound : Nat}
    (each : ∀ i u r x, (f i u r x).steps ≤ bound) (x : Triple X) :
    (select f x).steps ≤ bound + 5 := by
  rw [select]
  split
  · exact Nat.add_le_add_right (each _ _ _ _) 5
  · exact Nat.le_add_left _ _

theorem padded_sum (i : Slot q) (p : Earlier i → ℝ) :
    (∑ j : Slot q, if h : j.val < i.val + 1 then p ⟨j.val, h⟩ else 0) = ∑ r, p r := by
  let e : Earlier i ↪ Slot q := Fin.castLEEmb i.isLt
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro j miss
    apply dite_eq_right
    exact fun h ↦ miss ⟨⟨j.val, h⟩, rfl⟩
  · intro r
    rw [dite_eq_left (show (e r).val < i.val + 1 from r.isLt)]
    rfl

noncomputable def peerDraw (q : Nat) : Measure (Slot q) := Measure.uniformOfFinset Finset.univ

instance (q : Nat) : IsProbabilityMeasure (peerDraw q) := by
  constructor
  rw [peerDraw, Measure.uniformOfFinset_apply]
  simp [Slot, ENNReal.div_self]

theorem peer_prod {Y : Type} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (E : Set (Slot q × Y)) :
    ((peerDraw q).prod ν).real E =
      (∑ j, ν.real (Prod.mk j ⁻¹' E)) / ((q+1 : Nat) : ℝ) := by
  rw [measureReal_def, Measure.prod_apply (Set.to_countable E).measurableSet,
    peerDraw, Measure.uniformOfFinset, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, lintegral_dirac, ← Finset.mul_sum,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), div_eq_mul_inv, mul_comm]
  rfl

variable [∀ i, MeasurableSpace (X i)] (ν : ∀ i : Slot q, Bool → Measure (X i))

noncomputable def tripleLaw : Measure (Triple X) :=
  mix (X := fun i ↦ Slot q × X i) (fun i u ↦ (peerDraw q).prod (ν i u))

variable [∀ i u, IsProbabilityMeasure (ν i u)]

instance : IsProbabilityMeasure (tripleLaw ν) := by
  unfold tripleLaw
  infer_instance

variable [∀ i, Countable (X i)] [∀ i, MeasurableSingletonClass (X i)]

theorem section_prob (f : Code X) (i : Slot q) (u : Bool) :
    ((peerDraw q).prod (ν i u)).real
        {y | (select f (Repeat.choose i u y)).value = true} =
      (∑ r, (ν i u).real {x | (f i u r x).value = true}) / ((q+1 : Nat) : ℝ) := by
  rw [peer_prod, ← padded_sum i (fun r ↦ (ν i u).real {x | (f i u r x).value = true})]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases lt : j.val < i.val+1 <;> simp [Set.preimage, select, Repeat.choose, lt]

theorem select_average (f : Code X) (p : Repeated.Guard.Odds q) (b : Bool)
    (eq : ∀ i u r, (ν i u).real {x | (f i u r x).value = true} = p i u r b) :
    (tripleLaw ν).real {x | (select f x).value = true} = Repeated.Guard.average p b := by
  rw [tripleLaw, mix_real]
  have sectionEq (i : Slot q) (u : Bool) :
      ((peerDraw q).prod (ν i u)).real
        (Repeat.choose (X := fun j ↦ Slot q × X j) i u ⁻¹' {x : Triple X | (select f x).value = true}) =
        (∑ r, p i u r b) / ((q+1 : Nat) : ℝ) := by
    simp only [Set.preimage_ofPred_eq, section_prob, eq]
  simp only [sectionEq, ← Finset.sum_div, Repeated.Guard.average, Repeated.Guard.factor]
  ring

theorem uniform_triple (i : Slot q) (u : Bool) (r : Slot q) :
    (tripleLaw ν).real {x | x.1 = i ∧ x.2.1 = u ∧ x.2.2.1 = r} =
      1 / Repeated.Guard.factor q := by
  rw [tripleLaw, mix_real]
  have mass (j : Slot q) (v : Bool) :
      ((peerDraw q).prod (ν j v)).real
        (Repeat.choose (X := fun l ↦ Slot q × X l) j v ⁻¹'
          {x | x.1 = i ∧ x.2.1 = u ∧ x.2.2.1 = r}) =
        if j = i then if v = u then 1 / ((q+1 : Nat) : ℝ) else 0 else 0 := by
    rw [peer_prod]
    have ind (l : Slot q) : (ν j u).real {x | l = r} = if l = r then 1 else 0 := by
      by_cases eq : l = r <;> simp [eq]
    by_cases hij : j = i <;> by_cases huv : v = u <;>
      simp [Set.preimage, Repeat.choose, hij, huv, ind]
  simp only [mass, Repeated.Guard.factor]
  simp
  field_simp

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
