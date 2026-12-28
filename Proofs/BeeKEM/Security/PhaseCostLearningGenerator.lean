module

public import Proofs.BeeKEM.Security.PhaseCostLearningTrain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice)
open Lottery.AddressSampler (finite)
open scoped ENNReal

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open Lottery.AddressSampler (finite_prod finite_preserving)

structure Generator (α : Type) where
  width : Nat
  pos : 0 < width
  read : Fin width → Tick α

namespace Generator

variable {α β ι : Type} {n : Nat} (A : Generator α) (B : Generator β)

def get (i : Fin A.width) : α := (A.read i).value

def Law [MeasurableSpace α] (μ : Measure α) :=
  MeasurePreserving A.get (finite (Fin A.width)) μ

def both : Generator (α × β) where
  width := A.width*B.width
  pos := Nat.mul_pos A.pos B.pos
  read s :=
    let i : Fin A.width × Fin B.width := finProdFinEquiv.symm s
    let a := A.read i.1
    let b := B.read i.2
    ⟨(a.value,b.value),a.steps+b.steps+6⟩

variable (e : ι ≃ Fin n)

def array : Generator (ι → α) where
  width := A.width^n
  pos := Nat.pow_pos A.pos
  read s :=
    let data := Cost.Path.table fun j : Fin n ↦
      let d := digit A.pos s j
      let a := A.read d.value
      (⟨a.value,d.steps+a.steps+3⟩ : Tick α)
    ⟨fun i ↦ data.value (e i),data.steps+2⟩

def vector (n : Nat) : Generator (Fin n → α) := A.array (Equiv.refl (Fin n))

def unpack (w : Nat) (e : ι ≃ Fin n) : Fin (w^n) ≃ (ι → Fin w) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr e.symm (Equiv.refl _))

theorem array_value (s : Fin (A.width^n)) :
    (A.array e).get s = fun i ↦ A.get (unpack A.width e s i) := by
  funext i
  simp only [get,array,table_value,digit_value,Learning.select,Nat.mod_eq_of_lt s.isLt]
  rfl

variable [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

theorem law_both [SFinite ν] (a : A.Law μ) (b : B.Law ν) :
    (A.both B).Law (μ.prod ν) := by
  have eq := finite_preserving
    (finProdFinEquiv.symm : Fin (A.width*B.width) ≃ Fin A.width × Fin B.width)
  rw [← finite_prod] at eq
  exact (a.prod b).comp eq

variable [Fintype ι] [DecidableEq ι]

theorem finite_array (w : Nat) :
    finite (ι → Fin w) = Measure.pi (fun _ : ι ↦ finite (Fin w)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.pi_singleton]
  simp [finite,ENNReal.inv_pow]

theorem law_array [SigmaFinite μ] (a : A.Law μ) :
    (A.array e).Law (Measure.pi (fun _ : ι ↦ μ)) := by
  have eq := finite_preserving (unpack A.width e)
  rw [finite_array] at eq
  have step := measurePreserving_pi (fun _ : ι ↦ finite (Fin A.width))
    (fun _ ↦ μ) (f := fun _ ↦ A.get) (fun _ ↦ a)
  have same : (A.array e).get = (fun x i ↦ A.get (x i)) ∘ unpack A.width e :=
    funext (A.array_value e)
  unfold Law
  rw [same]
  exact step.comp eq

theorem law_vector (n : Nat) [SigmaFinite μ] (a : A.Law μ) :
    (A.vector n).Law (Measure.pi (fun _ : Fin n ↦ μ)) :=
  A.law_array _ a

section

variable {p u : Nat}

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem both_steps (a : ∀ i, (A.read i).steps ≤ p) (b : ∀ i, (B.read i).steps ≤ u)
    (s : Fin (A.both B).width) :
    ((A.both B).read s).steps ≤ p + u + 6 :=
  Nat.add_le_add_right (Nat.add_le_add (a _) (b _)) 6

def arrayBound (n p : Nat) := fillBound n (3*n+6+p+3) + 2

omit [MeasurableSpace α] [Fintype ι] [DecidableEq ι] in
theorem array_steps (a : ∀ i, (A.read i).steps ≤ p) (s : Fin (A.array e).width) :
    ((A.array e).read s).steps ≤ arrayBound n p := by
  apply Nat.add_le_add_right _ 2
  exact table_steps fun i ↦ Nat.add_le_add_right
    (Nat.add_le_add (digit_steps A.pos s i) (a _)) 3

theorem array_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ arrayBound (n z) (p z)) :=
  let part := ((PolyBound.const 3).mul pn).add (PolyBound.const 6)
  (fill_poly pn ((part.add pp).add (PolyBound.const 3))).add (PolyBound.const 2)

end

section

variable {α β ι : Nat → Type} {n : Nat → Nat}
    {A : ∀ z, Generator (α z)} {B : ∀ z, Generator (β z)}

structure Fast (A : ∀ z, Generator (α z)) : Prop where
  short : Short (fun z ↦ (A z).width)
  cost : ∃ p, PolyBound p ∧ ∀ z i, ((A z).read i).steps ≤ p z

theorem Fast.both (a : Fast A) (b : Fast B) :
    Fast (fun z ↦ (A z).both (B z)) := by
  obtain ⟨p,pp,u⟩ := a.cost
  obtain ⟨q,pq,v⟩ := b.cost
  exact ⟨a.short.mul b.short,_,(pp.add pq).add (PolyBound.const 6),
    fun z ↦ both_steps _ _ (u z) (v z)⟩

theorem Fast.array (a : Fast A) (e : ∀ z, ι z ≃ Fin (n z)) (pn : PolyBound n) :
    Fast (fun z ↦ (A z).array (e z)) := by
  obtain ⟨p,pp,u⟩ := a.cost
  exact ⟨Lottery.Retry.Compile.short_pow a.short pn,_,array_poly pn pp,
    fun z ↦ array_steps _ (e z) (u z)⟩

theorem Fast.vector (a : Fast A) (pn : PolyBound n) :
    Fast (fun z ↦ (A z).vector (n z)) :=
  a.array (fun z ↦ Equiv.refl (Fin (n z))) pn

end

end Generator

end Proofs.BeeKEM.Security.Live.Phase.Learning.Meter
