module

public import Proofs.BeeKEMVariants.D1.Index.ReadySchedulePermutation

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

def during (d k : ℕ) (y : Probe.Bits d) (n : ℕ) :=
  execute (population d k) (preprocess d k ++ (write d k y).take n)

theorem during_eq (d k : ℕ) (y : Probe.Bits d) (n : ℕ) :
    during d k y n = station (calendar (population d k)) (rows d k) (reader d k) (segment y n) := by
  rw [during,preprocess_eq,write_eq,fetch,← List.map_take]
  rfl

theorem consistent (d k : ℕ) (y z : Probe.Bits d) (n : ℕ)
    (same : ∀ j : Fin d, j.val < n → y j = z j) :
    during d k y n = during d k z n := by
  have agree : segment y n = segment z n := by
    rw [D1LocalShared.segment,D1LocalShared.segment,choicesOf,choicesOf,← List.map_take,← List.map_take]
    apply List.map_congr_left
    intro i mem
    obtain ⟨j,h,get⟩ := List.getElem_of_mem mem
    rw [List.getElem_take,List.getElem_finRange] at get
    have lt : j < n := h.trans_le (List.length_take_le _ _)
    rw [same i (by rw [← get]; exact lt)]
  rw [during_eq,during_eq,agree]

theorem step (d k : ℕ) (y : Probe.Bits d) (i : Fin d) :
    let s := during d k y i.val
    let r := writeStep d k i (y i)
    let j := 4 + 4*(2*i.val + (y i).toNat)
    Ledger.plan s r = .receive (recipient d k) j ∧
      s.hist.dag.past j ⊆ s.hist.inbox (recipient d k) ∧
      during d k y (i.val+1) = Ledger.step s r := by
  have no : label i (y i) ∉ segment y i.val := by
    have apart := segment_nodup y (i.val+1)
    rw [segment_step] at apart
    exact fun hit ↦ (List.nodup_append.mp apart).2.2 _ hit _ (List.mem_singleton_self _) rfl
  dsimp only
  rw [during_eq,during_eq,segment_step]
  exact next_step (calendar (population d k)) (rows d k) (reader d k) _ (segment_nodup y i.val) no

theorem start (d k : ℕ) (y : Probe.Bits d) :
    during d k y 0 = execute (population d k) (preprocess d k) := by simp [during]

theorem finish (d k : ℕ) (y : Probe.Bits d) :
    during d k y d = beforeQuery d k y := by
  rw [during_eq,beforeQuery_eq,D1LocalShared.segment,List.take_of_length_le (choice_count y).le]

theorem positive_iff (d k : ℕ) (y z : Probe.Bits d) (f : Probe.Row d k) :
    Ledger.plan (beforeQuery d k z) (positive d k y f) =
      .receive (recipient d k) (number (w := 2*d) (row f (y ∘ f))) ↔ ∀ j, z (f j) = y (f j) := by
  rw [positive,plan]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by nofun) (by assumption)

end BeeKEMVariants.Dynamic.D1ReadySchedule
