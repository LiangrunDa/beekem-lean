module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDContactPilotFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Lottery.AddressSampler (finite_preserving finite_prod)
open Learning.Meter.Generator (finite_array)
open scoped ENNReal

variable {α Ω : Type} {n C m w : Nat}

def total (n C : Nat) := n+n+(C+1)

def halves (α : Type) (a b : Nat) :
    (Fin (a+b) → α) ≃ (Fin a → α) × (Fin b → α) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl α)).trans
    (Equiv.sumArrowEquivProdArrow ..)

def layout (α : Type) (n C : Nat) :
    (Fin (total n C) → α) ≃ Rounds α n × α × (Fin C → α) :=
  (halves α (n+n) (C+1)).trans (Equiv.prodCongr
    ((halves α n n).trans
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ α) (fun _ ↦ α)).symm)
    (Fin.consEquiv (fun _ ↦ α)).symm)

def center (n C : Nat) : Fin (total n C) :=
  finSumFinEquiv (.inr (0 : Fin (C+1)) : Fin (n+n) ⊕ Fin (C+1))

theorem center_eq (v : Fin (total n C) → α) :
    (layout α n C v).2.1 = v (center n C) := rfl

def report (q k n C : Nat) (v : Fin (total n C) → Trace m) : Bool :=
  let u := layout (Trace m) n C v
  let H := scan q k u.1
  !possible q k u.2.1 || !((List.finRange C).any fun i ↦ hit H k u.2.1 (u.2.2 i))

def restore (f : α → Ω) (n C : Nat) (s : Rounds α n × α × (Fin C → α)) :
    Rounds Ω n × Ω × (Fin C → Ω) :=
  (fun i ↦ Prod.map f f (s.1 i),f s.2.1,fun i ↦ f (s.2.2 i))

theorem report_iff (X : Ω → Trace m) (q k n C : Nat) (s : Fin (total n C) → Ω) :
    report q k n C (X ∘ s) = true ↔ layout Ω n C s ∈ failed X q k n C := by
  simp only [report,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_false,List.mem_finRange,
    true_implies,failed,Set.mem_ofPred_eq,none,Bool.not_eq_true]
  rfl

theorem discrete_pairs (n w : Nat) :
    finite (Rounds (Fin w) n) = pairs (finite (Fin w)) n := by
  rw [pairs,finite_prod]
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.pi_singleton]
  simp [finite,ENNReal.inv_pow,Rounds]

theorem discrete (n C w : Nat) :
    finite (Rounds (Fin w) n × Fin w × (Fin C → Fin w)) =
      (pairs (finite (Fin w)) n).prod (exam (finite (Fin w)) C) := by
  rw [← discrete_pairs,exam,← finite_array,finite_prod,finite_prod]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Fin w → Ω}

theorem restore_law (src : MeasurePreserving f (finite (Fin w)) μ) (n C : Nat) :
    MeasurePreserving (restore f n C)
      (finite (Rounds (Fin w) n × Fin w × (Fin C → Fin w))) ((pairs μ n).prod (exam μ C)) := by
  rw [discrete]
  let η := finite (Fin w)
  have a := measurePreserving_pi (fun _ : Fin n ↦ η.prod η) (fun _ ↦ μ.prod μ)
    (f := fun _ ↦ Prod.map f f) (fun _ ↦ src.prod src)
  have b := measurePreserving_pi (fun _ : Fin C ↦ η) (fun _ ↦ μ) (f := fun _ ↦ f)
    (fun _ ↦ src)
  exact a.prod (src.prod b)

variable [Countable Ω] [MeasurableSingletonClass Ω]

theorem tryout_eq (src : MeasurePreserving f (finite (Fin w)) μ)
    (X : Ω → Trace m) (q k n C : Nat) :
    tryout μ X q k n C =
      Tally.portion (fun s : Fin (w^total n C) ↦ report q k n C (list (X ∘ f) s)) := by
  let e := finFunctionFinEquiv.symm.trans (layout (Fin w) n C)
  have law := (restore_law src n C).comp (finite_preserving e)
  rw [Training.portion,tryout,← law.measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg (Measure.real _)
  ext s
  exact (report_iff X q k n C (f ∘ finFunctionFinEquiv.symm s)).symm

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.Contact
