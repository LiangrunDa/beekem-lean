module

public import Proofs.BeeKEM.PPT.Frontier.PolarBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar

open Live Live.Wide Live.Wide.Select Levels
open Finset

variable {U : Type} {M : Nat}

private theorem projected_leaks (k : Nat) (I : Finset Nat) (d : Nat) (l : List (Query U)) :
    (Scan.leaks (ScreenLog.project (mask U k I) d l)).length ≤ (I.filter (d ≤ ·)).card := by
  induction l generalizing d with
  | nil => exact Nat.zero_le _
  | cons e l ih =>
    have sub : I.filter (d+1 ≤ ·) ⊆ I.filter (d ≤ ·) := by
      intro x hx
      obtain ⟨mem,le⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem,Nat.le_of_succ_le le⟩
    have weak := (ih (d+1)).trans (card_le_card sub)
    have strict (mem : d ∈ I) : (I.filter (d+1 ≤ ·)).card < (I.filter (d ≤ ·)).card := by
      refine card_lt_card ⟨sub,fun back ↦ ?_⟩
      exact Nat.not_succ_le_self d (mem_filter.mp (back (mem_filter.mpr ⟨mem,le_rfl⟩))).2
    rw [ScreenLog.project]
    cases e <;> try exact weak
    rw [ScreenLog.send]
    split
    · exact weak
    · rename_i keep
      have mem : d ∈ I := by
        by_contra absent
        simp [mask,absent] at keep
      exact (ih (d+1)).trans_lt (strict mem)

theorem projected_counters (k : Nat) (I : Finset Nat) (t : Transcript (User M)) :
    (RunBook.counters (ScreenLog.masked (mask (User M) k I) t)).card ≤ I.card := by
  unfold RunBook.counters
  exact card_image_le.trans ((List.toFinset_card_le _).trans
    ((projected_leaks k I 0 t.log).trans (card_filter_le _ _)))

theorem slots_project (p : Veil.Plan U) (d : Nat) (l : List (Query U)) :
    slots (ScreenLog.project p d l) = slots l := by
  induction l generalizing d with
  | nil => rfl
  | cons e l ih =>
    cases e <;> simp only [ScreenLog.project,ScreenLog.send,slots,ih]
    split <;> exact ih _

private theorem any_project (p : Veil.Plan U) (d : Nat) (l : List (Query U))
    (test : Query U → Bool) (same : ∀ u s, test (.create u 0) = test (.compromise u s)) :
    (ScreenLog.project p d l).any test = l.any test := by
  induction l generalizing d with
  | nil => rfl
  | cons e l ih =>
    rw [ScreenLog.project,List.any_cons,List.any_cons,ih]
    cases e <;> try rfl
    rw [ScreenLog.send]
    split
    · rw [same]
    · rfl

theorem marked (p : Veil.Plan U) (i : Nat) (t : Transcript U) :
    Screen.Marked i (ScreenLog.masked p t) ↔ Screen.Marked i t := by
  rw [← Screen.marked_iff,← Screen.marked_iff]
  simp only [ScreenLog.masked,
    any_project p 0 t.log (Screen.challengeAt (i+1)) (fun _ _ ↦ rfl),
    any_project p 0 t.log (Screen.updateAt (i+1)) (fun _ _ ↦ rfl)]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar
