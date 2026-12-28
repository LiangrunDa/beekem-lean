module

public import Proofs.BeeKEM.Security.CostPathProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Path

open MeasureTheory
open _root_.Proofs.BeeKEM.Security.Batch Batch.Path IdealSecret

variable {P : Suite} {W : Type} {h n R p : Nat} {width : Fin h → Nat}
  {D : Delivery P W n h} (V : Viewer D)

abbrev Random (P : Suite) (W : Type) (n : Nat) {h : Nat} (width : Fin h → Nat) :=
  (Nat × Nat) × Batch.Path.Sample P W n width

def hkrAt (slot : Bool × Fin h) (b : Bool) (x : Batch.Path.Sample P W n width) : Tick Bool :=
  let i := slot.2
  let layer : Batch.Tape P Unit (width i) := ((), x.2 i)
  let result := hkrFinish V slot.1 i x.1 (without x.2 i) (Batch.view layer)
    layer.2.2.2 (Batch.derived layer b)
  ⟨result.value, result.steps + width i * 5 + 5⟩

def cpaAt (slot : Bool × Fin h) (b : Bool) (x : Batch.Path.Sample P W n width) : Tick Bool :=
  let i := slot.2
  let layer : Batch.Tape P Unit (width i) := ((), x.2 i)
  let result := cpa V slot.1 i x.1 (without x.2 i) (Batch.view layer)
    (fun left right ↦ Batch.encrypt (P := P) layer.2.2.1 (if b then left else right) layer.2.2.2)
  ⟨result.value, result.steps + width i * 5 + 5⟩

theorem without_update (x : Blocks P width) (i : Fin h) (a : Block P (width i)) :
    without (Function.update x i a) i = without x i := by
  funext j ne
  exact Function.update_of_ne ne _ _

theorem hkr_refresh (d : Bool) (i : Fin h) (b : Bool)
    (t : Batch.Tape P (Batch.Path.Sample P W n width) (width i)) :
    (hkrAt V (d, i) b (FiniteRefresh.refresh (X := fun j ↦ Block P (width j)) i t)).value =
      (D.hkrTests width d i).run b t := by
  simp only [hkrAt, FiniteRefresh.refresh, Function.update_self, without_update,
    hkrFinish_value]
  rfl

theorem cpa_refresh (d : Bool) (i : Fin h) (b : Bool)
    (t : Batch.Tape P (Batch.Path.Sample P W n width) (width i)) :
    (cpaAt V (d, i) b (FiniteRefresh.refresh (X := fun j ↦ Block P (width j)) i t)).value =
      (D.cpaTests width d i).run b t := by
  simp only [cpaAt, FiniteRefresh.refresh, Function.update_self, without_update, cpa,
    messages_value D d, cpaFinish_value]
  cases b <;> rfl

def draws (width : Fin h → Nat) : Nat := 3 + ∑ i, (1 + 3 * width i)

theorem draws_le (limit : ∀ j, width j ≤ R) : draws width ≤ 3 + h * (1 + 3 * R) := by
  unfold draws
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ : Fin h, (1 + 3 * R) :=
        Finset.sum_le_sum (fun j _ ↦ Nat.add_le_add_left (Nat.mul_le_mul_left 3 (limit j)) 1)
    _ = _ := by simp

def run (call : Bool × Fin h → Bool → Batch.Path.Sample P W n width → Tick Bool)
    (b : Bool) (x : Random P W n width) : Tick Bool :=
  if x.1.1 < 1 ∧ x.1.2 < 2 * h then
    match ((plan Prod.mk) x.1.1).slot h h x.1.2 with
    | .idle => ⟨false, 12⟩
    | .run mark inv =>
      let r := call mark b x.2
      ⟨if inv then !r.value else r.value, r.steps + 3 * draws width + 12⟩
  else ⟨false, 12⟩

theorem run_value (call : Bool × Fin h → Bool → Batch.Path.Sample P W n width → Tick Bool)
    (b : Bool) (x : Random P W n width) :
    (run call b x).value = Averaging.run 1 h (fun _ ↦ h) (plan Prod.mk)
      (fun mark bit t ↦ (call mark bit t).value) b x := by
  simp only [run, Averaging.run, Averaging.play]
  split
  · split <;> simp_all [Averaging.Slot.play]
  · rfl

variable {V}

def runBound (h R p : Nat) :=
  programBound h R p + R * 5 + 5 + 3 * (3 + h * (1 + 3 * R)) + 12

theorem run_steps {call : Bool × Fin h → Bool → Batch.Path.Sample P W n width → Tick Bool}
    (limit : ∀ j, width j ≤ R)
    (each : ∀ d b x, (call d b x).steps ≤ programBound h R p + R * 5 + 5)
    (b : Bool) (x : Random P W n width) :
    (run call b x).steps ≤ runBound h R p := by
  simp only [run, runBound]
  split
  · split
    · exact (show 12 ≤ _ from by omega)
    · exact Nat.add_le_add_right (Nat.add_le_add (each _ _ _)
        (Nat.mul_le_mul_left 3 (draws_le limit))) 12
  · exact (show 12 ≤ _ from by omega)

theorem hkr_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (b : Bool) (x : Random P W n width) :
    (run (hkrAt V) b x).steps ≤ runBound h R p :=
  run_steps limit (fun d _ _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (hkrFinish_steps budget limit _ _ _ _ _ _ _)
      (Nat.mul_le_mul_right 5 (limit d.2))) 5) b x

theorem cpa_run_steps (budget : Bounded V p) (limit : ∀ j, width j ≤ R)
    (b : Bool) (x : Random P W n width) :
    (run (cpaAt V) b x).steps ≤ runBound h R p :=
  run_steps limit (fun d _ _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (cpa_steps budget limit _ _ _ _ _ _)
      (Nat.mul_le_mul_right 5 (limit d.2))) 5) b x

theorem run_poly {h R p : Nat → Nat} (hh : PolyBound h) (hr : PolyBound R) (hp : PolyBound p) :
    PolyBound (fun z ↦ runBound (h z) (R z) (p z)) :=
  let prep := (PolyBound.const 3).add
    (hh.mul ((PolyBound.const 1).add ((PolyBound.const 3).mul hr)))
  ((((program_poly hh hr hp).add (hr.mul (PolyBound.const 5))).add (PolyBound.const 5)).add
    ((PolyBound.const 3).mul prep)).add (PolyBound.const 12)

theorem reindex {α : Type} (G : (Bool × Fin h) → Bool → ℝ) (H : α → Bool → ℝ)
    (F : Bool → Fin h → α) (eq : ∀ d i b, G (d, i) b = H (F d i) b) (b : Bool) :
    avg G Prod.mk b = avg H F b := by
  unfold avg Averaging.uniform
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [plan, Averaging.Row.slot]
  split_ifs <;> simp [Averaging.prob, eq]

section Law

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
    (V) (S : Batch.Path.Sources P W) (width : Fin h → Nat)

theorem hkr_law (b : Bool) :
    ((Averaging.draw 1 h).prod (S.samples n width)).real
      {x | (run (hkrAt V) b x).value = true} = D.testH width S b := by
  simp_rw [run_value]
  rw [Averaging.run_law (fun _ _ ↦ measurable_of_countable _)]
  apply reindex _ (Batch.hkr (S.tapes n width)) (D.hkrTests width) _ b
  intro d i bit
  let E := {x : Batch.Path.Sample P W n width | (hkrAt V (d, i) bit x).value = true}
  have e := (S.refresh n width i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet
  exact e.symm.trans (congrArg (S.tapes n width (width i)).real
    (Set.ext (fun t ↦ by simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hkr_refresh]; rfl)))

theorem cpa_law (b : Bool) :
    ((Averaging.draw 1 h).prod (S.samples n width)).real
      {x | (run (cpaAt V) b x).value = true} = D.testE width S b := by
  simp_rw [run_value]
  rw [Averaging.run_law (fun _ _ ↦ measurable_of_countable _)]
  apply reindex _ (Batch.cpa (S.tapes n width)) (D.cpaTests width) _ b
  intro d i bit
  let E := {x : Batch.Path.Sample P W n width | (cpaAt V (d, i) bit x).value = true}
  have e := (S.refresh n width i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet
  exact e.symm.trans (congrArg (S.tapes n width (width i)).real
    (Set.ext (fun t ↦ by simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, cpa_refresh]; rfl)))

end Law

end Proofs.BeeKEM.Security.Cost.Path
