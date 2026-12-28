module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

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

variable {m q B k w a : Nat}

noncomputable def drop (k : Nat) (Y : Fin w → Trace m) (D : Sketch m q B) : Fin w → Bool := by
  classical
  exact fun i ↦ decide (¬accepts k D (Y i))

theorem drop_iff {Y : Fin w → Trace m} {D : Sketch m q B} {i : Fin w} :
    drop k Y D i = false ↔ accepts k D (Y i) := by
  classical
  simp [drop]

noncomputable def best (q k B : Nat) (Y : Fin w → Trace m) : Sketch m q B :=
  (Finset.exists_min_image Finset.univ
    (fun D : Sketch m q B ↦ Tally.portion (drop k Y D)) Finset.univ_nonempty).choose

theorem minimal (k : Nat) (Y : Fin w → Trace m) (D : Sketch m q B) :
    Tally.portion (drop k Y (best q k B Y)) ≤ Tally.portion (drop k Y D) :=
  (Finset.exists_min_image Finset.univ
    (fun U : Sketch m q B ↦ Tally.portion (drop k Y U))
    Finset.univ_nonempty).choose_spec.2 D (Finset.mem_univ _)

theorem trained (q k B : Nat) (Y : Fin w → Trace m) (ok : Accept q k B Y) (j : Fin w) :
    accepts k (best q k B Y) (Y j) := by
  obtain ⟨D,pass⟩ := record (to_profiles ok.2 ok.1)
  have le := minimal k Y D
  have zero : Tally.yes (drop k Y D) = ∅ := by
    ext i
    simp [Tally.yes,drop_iff.mpr (pass _ (Set.mem_range_self i))]
  by_contra no
  have lower : 0 < (Tally.yes (drop k Y (best q k B Y))).card :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Bool.eq_true_of_not_eq_false fun hit ↦ no (drop_iff.mp hit)⟩⟩
  have pos : 0 < w := j.pos
  unfold Tally.portion at le
  rw [zero,Finset.card_empty,Nat.cast_zero,zero_div,Fintype.card_fin] at le
  exact (not_le_of_gt (by positivity)) le

noncomputable def bad (q k B : Nat) (Y : Fin w → Trace m) (t : Nat) :
    Fin (w^t) → Bool := by
  classical
  exact fun s ↦ decide (¬Accept q k B (list Y s))

theorem bad_iff {t : Nat} {Y : Fin w → Trace m} {s : Fin (w^t)} :
    bad q k B Y t s = false ↔ Accept q k B (list Y s) := by
  classical
  simp [bad]

theorem mean_iff (p : Fin w → Bool) :
    Tally.portion p = mean ({i | p i = true}.indicator fun _ ↦ (1 : ℝ)) := by
  simp only [Tally.portion,Tally.yes,Fintype.card_fin,mean,Finset.natCast_card_filter,
    Set.indicator,Set.mem_ofPred_eq]

theorem bad_le {Y : Fin w → Joint.Pair m} {E : Fin w → Bool} (pw : 0 < w) (t : Nat)
    (clear : Clear q k (Ideal.pool Y E))
    (spr : sparse (observation m q) k (Ideal.pool Y E) B) :
    Tally.portion (bad q k B (fun i ↦ Y i false) t) ≤ t * Tally.portion E := by
  classical
  rw [mean_iff,Training.portion E]
  let S := {i | E i = true}
  refine le_trans (Common.Sample.mean_le ?_) (Teach.train_bad pw S id t)
  intro s
  by_cases h : Teach.spoilt S id s
  · simp only [Set.indicator_of_mem (show s ∈ {s | Teach.spoilt S id s} from h)]
    simp [Set.indicator]
    split <;> simp
  have sub : Set.range (list (fun i ↦ Y i false) s) ⊆ Ideal.pool Y E := by
    rintro x ⟨j,rfl⟩
    exact ⟨finFunctionFinEquiv.symm s j,Bool.eq_false_iff.mpr (fun e ↦ h ⟨j,e⟩),rfl⟩
  have no := bad_iff.mpr (show Accept q k B (list (fun i ↦ Y i false) s) from
    ⟨fun x hx ↦ clear _ (sub hx),Ordinary.sparse_sub spr sub⟩)
  simp [Set.indicator,no,h]

theorem deletion_le (pw : 0 < w) (pa : 0 < a) (q k B r : Nat) (Y : Fin w → Trace m) :
    Tally.portion (drop k Y (best q k B Y)) ≤
      Tally.portion (bad q k B Y (a*(Teach.capacity m q (columns B) 1+r))) +
        1 / (2:ℝ)^r + 1 / (a:ℝ) := by
  classical
  let t := a*(Teach.capacity m q (columns B) 1+r)
  let E := fun D : Sketch m q B ↦ {i : Fin w | drop k Y D i = true}
  let model := fun s : Fin (w^t) ↦ best q k B (list Y s)
  have prob : IsProbabilityMeasure (finite (Fin w)) := by
    constructor
    simp [finite,Measure.uniformOfFinset_apply,ENNReal.div_self,pw.ne']
  have eq : Matched (finite (Fin w)) id id := fun _ ↦ rfl
  rw [mean_iff (bad q k B Y _)]
  refine le_trans ?_ (generalize pw pa (size m q B).le eq E r model _
    (fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s) ?_)
  · rw [← mean_const (Nat.pow_pos pw : 0 < w^t) (Tally.portion _)]
    apply Common.Sample.mean_le
    intro s
    exact (minimal k Y (model s)).trans_eq (Training.portion _)
  intro s j no
  apply le_of_eq
  symm
  apply Set.indicator_of_mem
  apply Bool.eq_true_of_not_eq_false
  intro yes
  have prop := trained q k B (list Y s) (bad_iff.mp yes) j
  exact Bool.noConfusion (((drop_iff (Y := Y) (i := finFunctionFinEquiv.symm s j)).mpr prop).symm.trans no)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
