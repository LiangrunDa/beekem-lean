module

public import Proofs.BeeKEM.Security.FreshTape

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory FreshTape
open scoped ENNReal

inductive ReadTree (K T : Type) where
  | stop (result : T)
  | reveal (pos : Nat) (value : K) (next : K → ReadTree K T)
  | ask (pos ord : Nat) (value : K) (next : K → ReadTree K T)

namespace ReadTree

variable {K T : Type}

abbrev Policy (K : Type) := Nat → Nat → K → K

def eval (p : Policy K) : ReadTree K T → T
  | .stop result => result
  | .reveal _ x next => eval p (next x)
  | .ask e j x next => eval p (next (p e j x))

def Fresh (f : Nat → Nat → Nat) (free : Nat → Prop) : ReadTree K T → Prop
  | .stop _ => True
  | .reveal _ _ next => ∀ z, Fresh f free (next z)
  | .ask e j _ next => free (f e j) ∧
      ∀ z, Fresh f (fun i ↦ free i ∧ i ≠ f e j) (next z)

def Once (free : Nat → Prop) : ReadTree K T → Prop
  | .stop _ => True
  | .reveal e _ next => free e ∧ ∀ z, Once (fun i ↦ free i ∧ i ≠ e) (next z)
  | .ask e _ _ next => free e ∧ ∀ z, Once (fun i ↦ free i ∧ i ≠ e) (next z)

def Bounded (q : Nat) : ReadTree K T → Prop
  | .stop _ => True
  | .reveal _ _ next => ∀ z, Bounded q (next z)
  | .ask e _ _ next => e < q ∧ ∀ z, Bounded q (next z)

variable {D : ReadTree K T} {f : Nat → Nat → Nat} {free more : Nat → Prop}

theorem Fresh.mono (h : D.Fresh f free) (le : ∀ i, free i → more i) : D.Fresh f more := by
  induction D generalizing free more with
  | stop => trivial
  | reveal _ _ _ ih => exact fun z ↦ ih z (h z) le
  | ask _ _ _ _ ih =>
    exact ⟨le _ h.1, fun z ↦ ih z (h.2 z) (fun i hi ↦ ⟨le i hi.1, hi.2⟩)⟩

theorem Once.by_position (h : D.Once free) : D.Fresh (fun e _ ↦ e) free := by
  induction D generalizing free with
  | stop => trivial
  | reveal _ _ _ ih => exact fun z ↦ (ih z (h.2 z)).mono (fun _ a ↦ a.1)
  | ask _ _ _ _ ih => exact ⟨h.1, fun z ↦ ih z (h.2 z)⟩

theorem Once.mono (h : D.Once free) (le : ∀ i, free i → more i) : D.Once more := by
  induction D generalizing free more with
  | stop => trivial
  | reveal _ _ _ ih | ask _ _ _ _ ih =>
    exact ⟨le _ h.1, fun z ↦ ih z (h.2 z) (fun i hi ↦ ⟨le i hi.1, hi.2⟩)⟩

def indexed (f : Nat → Nat → Nat) (t : Nat → K) : Policy K := fun e j _ ↦ t (f e j)

theorem Fresh.congr (h : D.Fresh f free) {s t : Nat → K} (eq : ∀ i, free i → s i = t i) :
    D.eval (indexed f s) = D.eval (indexed f t) := by
  induction D generalizing free with
  | stop => rfl
  | reveal _ x _ ih => exact ih _ (h x) eq
  | ask e j _ _ ih =>
    rw [eval, eval, show indexed f s e j = indexed f t e j from funext fun _ ↦ eq _ h.1]
    exact ih _ (h.2 _) (fun i hi ↦ eq i hi.1)

section Measurable

variable [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K]

theorem measurable_eval {X : Type} [MeasurableSpace X] (D : ReadTree K T) (P : T → Prop)
    (p : X → Policy K) (meas : ∀ e j z, Measurable fun x ↦ p x e j z) :
    MeasurableSet {x | P (D.eval (p x))} := by
  induction D with
  | stop t =>
    by_cases h : P t <;> simp [eval, h]
  | reveal _ v _ ih => exact ih v
  | ask e j v go ih =>
    have eq : {x | P (eval (p x) (ask e j v go))} =
        ⋃ z : K, (fun x ↦ p x e j v) ⁻¹' {z} ∩ {x | P ((go z).eval (p x))} := by
      ext x
      simp [eval]
    rw [eq]
    exact MeasurableSet.iUnion fun z ↦
      ((meas e j v) (measurableSet_singleton z)).inter (ih z)

end Measurable

section Probability

variable [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν] (P : T → Prop)

open scoped Classical in

noncomputable def independent : ReadTree K T → ℝ≥0∞
  | .stop t => if P t then 1 else 0
  | .reveal _ x next => independent (next x)
  | .ask _ _ _ next => ∫⁻ z, independent (next z) ∂ν

variable [Countable K] [MeasurableSingletonClass K]

theorem Fresh.probability (h : D.Fresh f free) :
    series ν {t | P (D.eval (indexed f t))} = D.independent ν P := by
  induction D generalizing free with
  | stop x =>
    by_cases hx : P x <;> simp [eval, independent, hx]
  | reveal _ x _ ih => exact ih _ (h x)
  | ask e j v go ih =>
    let F := ask e j v go
    have m : MeasurableSet {t | P (F.eval (indexed f t))} :=
      F.measurable_eval P _ fun _ _ _ ↦ measurable_pi_apply _
    have r := preserving ν (f e j)
    rw [← r.measure_preimage m.nullMeasurableSet, Measure.prod_apply (m.preimage r.measurable)]
    rw [independent]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    refine Eq.trans ?_ (ih z (h.2 z))
    apply congrArg (series ν)
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, eval, indexed, replace, Function.update_self]
    exact iff_of_eq (congrArg P ((h.2 z).congr (s := Function.update t (f e j) z) (t := t)
      fun i hi ↦ Function.update_of_ne hi.2 _ _))

theorem change_index {g : Nat → Nat → Nat}
    (left : D.Fresh f free) (right : D.Fresh g more) :
    series ν {t | P (D.eval (indexed f t))} = series ν {t | P (D.eval (indexed g t))} :=
  (left.probability ν P).trans (right.probability ν P).symm

end Probability
end ReadTree
end Proofs.BeeKEM.Security
