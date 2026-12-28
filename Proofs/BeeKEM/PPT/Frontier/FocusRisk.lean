module

public import Proofs.BeeKEM.PPT.Frontier.FocusOrigin

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

namespace Focus

open MeasureTheory
open Phase.Private.Single (coins)
open Phase.Private.Window.Sampler.Bucket (half half_poly)
open Residual (magnitude)
open BatchFit.Prune (mean_abs_le)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {Y : Training.Panel.Players P bits m q}
    {X : Nat → Derived.Actors P bits m q}

def Stages (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q)
    (Y : Training.Panel.Players P bits m q) : Prop :=
  ∀ a z (i : Fin (Phase.Private.count r z)) (v : Fin (Phase.Private.count (coins bits q) z)) ids,
    Y a (Extra.join r (coins bits q) z (i,v)).val z ids =
      Phase.stage (Single.schedule (q z)) a (Single.code bits q z v) (X i.val z ids)

theorem raw_stages (D : Phase.Private.Original P bits m σ r) :
    Stages (q := q) r (fun j z _ ↦ rawPlayer q D j z) (fun a j z _ ↦ rawPlayer q (Single.raw q D a) j z) :=
  fun a z i v _ ↦ Single.raw_value D q a z i v

theorem flex_stages (T : Tagged P bits m q σ r) :
    Stages r (flexPlayer T) (fun a ↦ flexPlayer (Single.flex T a)) :=
  fun a z i v ids ↦ Single.flex_value T a z i v ids

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def possible (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q) (i : Nat) : Residual.Amount :=
  BatchFit.Prune.Cap.amount q fun z a ↦
    (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real {ω |
      ∃ y, let u := Joint.run a (protocol S hh m q z) (f z) (X i z) (ω.1,y) false
           Game.Accept a true u ∧ Pending (q z) u}

noncomputable def risk (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Residual.Amount :=
  Phase.Randomize.avg (Phase.Private.count r) (possible hh S f X)

theorem lost_le (stages : Stages r X Y) (once : Once Y)
    (z k : Nat) (i : Fin (Phase.Private.count r z))
    (v : Fin (Phase.Private.count (coins bits q) z)) :
    |(focusBook m q).lost hh S f Y (Extra.join r (coins bits q) z (i,v)).val z k| ≤
      possible hh S f X i.val z k := by
  let j := (Extra.join r (coins bits q) z (i,v)).val
  let a := Phase.cap (q z+1) k
  let μ := law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  let E := fun b ↦ {ω | let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
                        Game.Accept a true t ∧ ¬ (focusBook m q).Pass j z a t}
  have bound (b : Bool) : μ.real (E b) ≤ possible hh S f X i.val z k := by
    refine measureReal_mono ?_
    intro ω e
    have bad := pending hh S f Y a j z ω b (once a j z) e.1 e.2
    have hit : Game.Accept a true (Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b) := e.1
    have eq : Y a j z = fun ids ↦
        Phase.stage (Single.schedule (q z)) a (Single.code bits q z v) (X i.val z ids) :=
      funext (stages a z i v)
    rw [eq] at bad hit
    exact origin _ _ _ _ _ _ _ _ hit bad
  change |μ.real (E true) - μ.real (E false)| ≤ _
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans (bound true),
    (sub_le_self _ measureReal_nonneg).trans (bound false)⟩

theorem residual_le (stages : Stages r X Y) (once : Once Y) (z k : Nat) :
    |(focusBook m q).residual hh S f (focusWidth bits q r) Y z k| ≤
      risk hh S f r X z k := by
  unfold Book.residual risk Phase.Randomize.avg focusWidth
  rw [Extra.split]
  apply mean_abs_le
  intro i
  refine (mean_abs_le (fun v ↦ lost_le (hh := hh) (S := S) (f := f)
    stages once z k i v)).trans ?_
  exact (mean_const (Phase.Private.positive (coins bits q) z) _).le

theorem bound (stages : Stages r X Y) (once : Once Y) (z k : Nat) :
    magnitude (compensate q ((focusBook m q).residual hh S f (focusWidth bits q r) Y)) z k ≤
      (half (q z) : ℝ≥0∞) * magnitude (risk hh S f r X) z k := by
  simp only [compensate, magnitude, abs_mul, Nat.abs_cast,
    ENNReal.ofReal_mul (Nat.cast_nonneg (half (q z))), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    ((residual_le stages once z k).trans (le_abs_self _))) _

end Focus

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
