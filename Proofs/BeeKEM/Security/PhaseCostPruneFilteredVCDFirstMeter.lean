module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFirstPrivate
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelCharge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First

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

namespace Meter

open Cost (Tick every every_true)
open Learning.Meter (TraceCode)
open Filtered.Meter (mark mark_value)
open VCD.Meter (cache locate locate_value matchAt_value)
open Panel.Meter (field scan scan_value test verify_steps)
open Learning.Meter.Generator (finite_array)
open Lottery.AddressSampler (finite_preserving)
open scoped ENNReal

variable {m q t B : Nat}

def score (q k : Nat) (Y : Fin t → Trace m) : Tick Nat :=
  let T := cache (field m q) k Y
  let H := locate 1 T.value (fun _ ↦ true)
  let V := scan (test T.value H.value) (List.finRange t)
  let G := every (List.finRange t) fun i ↦
    let s := mark q k (Y i)
    ⟨s.value.1,s.steps+1⟩
  ⟨if G.value then V.value.length else t,T.steps+H.steps+V.steps+G.steps+10*t+9⟩

theorem score_value (q k : Nat) (Y : Fin t → Trace m) :
    (score q k Y).value = sizeAt q k Y := by
  simp only [score,scan_value,test,locate_value,matchAt_value,every_true,mark_value,
    sizeAt,List.all_eq_true]
  rfl

theorem score_steps (q k : Nat) (Y : Fin t → Trace m) (len : TraceCode.Sized q Y) :
    (score q k Y).steps ≤ Panel.Meter.price m q t 0 :=
  verify_steps q k 0 Y len

theorem score_small (q k : Nat) (Y : Fin t → Trace m) : (score q k Y).value ≤ t := by
  rw [score_value]
  exact size_le ..

section Law

variable {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Nat} {f : Fin w → Ω}

theorem score_mean (src : MeasurePreserving f (finite (Fin w)) μ)
    (X : Ω → Trace m) (q k t : Nat) :
    expected μ X q k t =
      mean (fun s : Fin (w^t) ↦ ((score q k (list (X ∘ f) s)).value : ℝ)) := by
  have allDraw := measurePreserving_pi (fun _ : Fin t ↦ finite (Fin w))
    (fun _ ↦ μ) (f := fun _ ↦ f) (fun _ ↦ src)
  have split := finite_preserving
    (finFunctionFinEquiv.symm : Fin (w^t) ≃ (Fin t → Fin w))
  rw [finite_array] at split
  have law := allDraw.comp split
  rw [expected,drawsOf,← law.map_eq,integral_map law.measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,integral_fintype Integrable.of_finite]
  simp only [mean,score_value,measureReal_def,finite,
    Measure.uniformOfFinset_apply_singleton,Finset.mem_univ,ite_true,Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,← Finset.mul_sum,
    div_eq_inv_mul]
  rfl

def heavy (Y : Fin w → Trace m) (q k B t : Nat) : Bool :=
  decide (B * w^t < ∑ s : Fin (w^t), (score q k (list Y s)).value)

theorem flag_eq (src : MeasurePreserving f (finite (Fin w)) μ) (pw : 0 < w)
    (X : Ω → Trace m) (q k B t : Nat) :
    flag μ X q k B t = heavy (X ∘ f) q k B t := by
  apply Bool.eq_iff_iff.mpr
  rw [flagged,score_mean src,mean,heavy,decide_eq_true_eq,lt_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

end Law

variable {bits m q w r : Nat → Nat} {Y : Pairs bits m q w}

abbrev Key (bits q w t : Nat → Nat) (z : Nat) :=
  Fin ((widthOf bits q w z)^t z)

def run (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z)
    (t : Nat → Nat) (z k : Nat) (s : Key bits q w t z) : Tick Nat :=
  let a := Ideal.clamp (q z+2) k
  let v := V.gather (width_pos bits q pw) t z a.value (Panel.Meter.init bits q z) s
  let u := score (q z) a.value v.value
  ⟨u.value,a.steps+v.steps+u.steps+4⟩

theorem run_value (V : TraceCode (Training.Meter.records Y)) (pw : ∀ z, 0 < w z)
    (t : Nat → Nat) (z k : Nat) (s : Key bits q w t z) :
    (run V pw t z k s).value =
      (score (q z) (cap (q z+1) k) (list (logs Y z (cap (q z+1) k)) s)).value := by
  have eq : (Ideal.clamp (q z+2) k).value = cap (q z+1) k := Ideal.clamp_value _ _
  simp only [run,eq,V.gather_value]
  rfl

theorem short (pb : PolyBound bits) (pq : PolyBound q)
    (sw : Lottery.Short w) {t : Nat → Nat} (pt : PolyBound t) :
    Lottery.Short (Learning.size (widthOf bits q w) t) :=
  Learning.Meter.short_size (Learning.Meter.width_short pb pq sw) pt

theorem uniform {Y : Nat → Pairs bits m q w} (V : ∀ j, TraceCode (Training.Meter.records (Y j)))
    (pw : ∀ z, 0 < w z) (pm : PolyBound m) (pq : PolyBound q)
    (ok : Training.Meter.Bounded V) {t : Nat → Nat} (pt : PolyBound t) :
    ∃ v, PolyBound v ∧ ∀ j z k, 1 ≤ k → ∀ s, (run (V j) pw t z k s).steps ≤ v z := by
  obtain ⟨p,pp,fee⟩ := Training.Meter.arrays V pw pt ok
  let a := ((PolyBound.const 3).mul (pq.add (PolyBound.const 2))).add (PolyBound.const 1)
  refine ⟨_,((a.add pp).add (Panel.Meter.price_poly pm pq pt (PolyBound.const 0))).add
    (PolyBound.const 4),?_⟩
  intro j z k hk s
  let c := Ideal.clamp (q z+2) k
  have pos : 1 ≤ c.value := (Ideal.clamp_value _ _).symm ▸ cap_pos (q z+1) hk
  obtain ⟨cost,len⟩ := fee j z c.value pos (Panel.Meter.init bits q z) s
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Ideal.clamp_steps _ _) cost)
    (score_steps _ _ _ len)) _

end Meter

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel.First
