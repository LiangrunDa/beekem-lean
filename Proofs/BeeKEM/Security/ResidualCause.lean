module

public import Proofs.BeeKEM.Security.ResidualOneKey

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (C : Menu m q L) (k : Nat) (t : Transcript (User m))

def timely (q k : Nat) (t : Transcript (User m)) : Bool :=
  (List.finRange (q+1)).all fun i ↦ !(Screen.judge k i.val t) ||
    Scan.timed (least t.dag t.log i) t.dag t.log k (i.val+1)

theorem timely_iff :
    timely q k t = true ↔ ∀ i : Slot q, Screen.Accept k i.val t →
      (least t.dag t.log i).Timed t.dag t.log k (i.val+1) := by
  simp only [timely, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', Scan.timed_iff, ← Screen.judge_iff]
  apply forall_congr'
  intro i
  cases Screen.judge k i.val t <;> simp

theorem outside_timely :
    outside (timely q k) k t ↔
      ∃ i : Slot q, Screen.Accept k i.val t ∧
        ¬ ∃ T : Mask m q, T.row i = true ∧ T.Required t.dag t.log ∧ T.Timed t.dag t.log k (i.val+1) := by
  simp only [outside, Bool.eq_false_iff, Ne, timely_iff, ← least_timed_iff]
  push Not
  exact ⟨fun h ↦ h.2, fun ⟨i,sc,miss⟩ ↦ ⟨sc.1, i, sc, miss⟩⟩

theorem timely_of_required (covered : requiredScreen C k t = true) : timely q k t = true :=
  (timely_iff k t).mpr fun i score ↦
    C.timed_of_required ((requiredScreen_iff C k t).mp covered i score)

def represented : Bool := requiredScreen C k t || !(timely q k t)

theorem outside_represented :
    outside (represented C k) k t ↔ outside (requiredScreen C k) k t ∧ timely q k t = true := by
  simp [outside, represented, and_assoc]

theorem split :
    outside (requiredScreen C k) k t ↔
      outside (timely q k) k t ∨ outside (represented C k) k t := by
  rw [outside_represented]
  constructor
  · intro h
    cases a : timely q k t with
    | false => exact .inl ⟨h.1,a⟩
    | true => exact .inr ⟨h,rfl⟩
  · rintro (h|h)
    · exact ⟨h.1, Bool.eq_false_iff.mpr fun ok ↦
        (by decide : true ≠ false) ((timely_of_required C k t ok).symm.trans h.2)⟩
    · exact h.1

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem rate_split (b : Bool) :
    rate (requiredScreen C k) D f B k μ b =
      rate (timely q k) D f B k μ b + rate (represented C k) D f B k μ b := by
  have eq : event (requiredScreen C k) D f B k b =
      event (timely q k) D f B k b ∪ event (represented C k) D f B k b :=
    Set.ext fun _ ↦ split C k _
  unfold rate
  rw [eq]
  apply measureReal_union _ (measurable ..)
  exact Set.disjoint_left.mpr fun _ a b ↦ (by decide : true ≠ false)
    (((outside_represented C k _).mp b).2.symm.trans a.2)

theorem difference_split :
    diff (rate (requiredScreen C k) D f B k μ) =
      diff (rate (timely q k) D f B k μ) + diff (rate (represented C k) D f B k μ) := by
  simp only [diff, rate_split]
  ring

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
