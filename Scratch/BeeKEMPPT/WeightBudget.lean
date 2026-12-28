import Proofs.BeeKEM.Security.SelectLevelsFoldClear

namespace BeeKEM.WeightBudget

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live Live.Wide Live.Wide.Select Levels
open Finset

variable {m q h : ℕ} {k : ℕ} {hh : 0 < h} {i : Slot q} {t : Transcript (User m)}

def Local (E : Evidence m q h) (w e : Address m q h → ℝ) : Prop :=
  (∀ a, 0 ≤ e a) ∧ (∀ a, Links.stop E a → w a ≤ e a) ∧
  ∀ a b, Links.edge true E a b → w a ≤ e a + w b

variable {w e : Address m q h → ℝ}

theorem bound (p : Local (Evidence.byLog q h k t) w e)
    (out : ¬ Online.Cuts.Full hh k i t) :
    w (Links.root hh i) ≤ ∑ a, e a := by
  classical
  let E := Evidence.byLog q h k t
  let r : Address m q h := Links.root hh i
  let down (a : Address m q h) := univ.filter fun b : Address m q h ↦ Links.rank b ≤ Links.rank a
  have below {s u : Finset (Address m q h)} (sub : s ⊆ u) :
      ∑ a ∈ s, e a ≤ ∑ a ∈ u, e a :=
    sum_le_sum_of_subset_of_nonneg sub (fun a _ _ ↦ p.1 a)
  by_contra! large
  have high (b : Address m q h) (path : TracePlan.Route E r b) :
      ∑ a ∈ down b, e a < w b := by
    induction path with
    | refl => exact lt_of_le_of_lt (below (subset_univ _)) large
    | @tail a b _ link ih =>
      have lt : Links.rank b < Links.rank a := link.1
      have sub : insert a (down b) ⊆ down a := by
        intro v mem
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp mem with rfl | hv
        · exact le_rfl
        exact (mem_filter.mp hv).2.trans lt.le
      have miss : a ∉ down b := fun ha ↦ lt.not_ge (mem_filter.mp ha).2
      have cut := below sub
      rw [sum_insert miss] at cut
      exact lt_of_add_lt_add_left ((cut.trans_lt ih).trans_le
        (p.2.2 a b (Evidence.byLog_unique link)))
  apply out
  have valid : E.Valid (TracePlan.extract E r) := by
    refine TracePlan.valid_of_open fun b path bad ↦ ?_
    have mem : b ∈ down b := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    exact (high b path).not_ge ((p.2.1 b bad).trans (single_le_sum (fun a _ ↦ p.1 a) mem))
  exact TracePlan.full_of_valid valid (TracePlan.deep E hh i).ge

theorem exact_cost (hh : 0 < h) (k : ℕ) (i : Slot q) (t : Transcript (User m))
    (c : ℝ) (hc : 0 ≤ c) :
    letI := Classical.propDecidable
    IsLeast {s : ℝ | ∃ w e, Local (Evidence.byLog q h k t) w e ∧
      w (Links.root hh i) = c ∧ s = ∑ a, e a}
      (if Online.Cuts.Full hh k i t then 0 else c) := by
  classical
  let E := Evidence.byLog q h k t
  let r : Address m q h := Links.root hh i
  by_cases hit : Online.Cuts.Full hh k i t
  · rw [ite_eq_left hit]
    let W (a : Address m q h) : ℝ := if E.optimal.mark a then c else 0
    have root : E.optimal.mark r = true := (Links.root_mark hh).mpr hit.ge
    constructor
    · refine ⟨W, fun _ ↦ 0, ⟨fun _ ↦ le_rfl, ?_, ?_⟩, ite_eq_left root, by simp⟩
      · intro a bad
        exact (ite_eq_right fun on ↦ Links.stop_blocks bad
          (TracePlan.test_of_mark E.optimal_valid on)).le
      intro a b link
      rw [zero_add]
      by_cases on : E.optimal.mark a = true
      · have yes := Links.forced link (TracePlan.test_of_mark E.optimal_valid on)
        exact le_of_eq ((ite_eq_left on).trans (ite_eq_left yes).symm)
      simp only [W, ite_eq_right on]
      split <;> first | exact hc | exact le_rfl
    rintro s ⟨w,e,ok,_,rfl⟩
    exact sum_nonneg fun a _ ↦ ok.1 a
  rw [ite_eq_right hit]
  let W (a : Address m q h) : ℝ := if a = r then c else 0
  have nn (a) : 0 ≤ W a := by unfold W; split <;> first | exact hc | exact le_rfl
  constructor
  · exact ⟨W, W, ⟨nn, fun _ _ ↦ le_rfl, fun _ b _ ↦ le_add_of_nonneg_right (nn b)⟩,
      ite_eq_left rfl, by simp [W]⟩
  rintro s ⟨w,e,ok,eq,rfl⟩
  exact eq ▸ bound ok hit

end BeeKEM.WeightBudget
