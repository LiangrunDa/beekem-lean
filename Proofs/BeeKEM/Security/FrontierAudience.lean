module

public import Proofs.BeeKEM.Security.FrontierDelivery
public import Proofs.BeeKEM.Security.FrontierRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan

variable {m q h k d : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

def audience (t : Transcript (User m)) : Finset (User m) :=
  (t.log.filterMap fun r ↦ match r with
    | .deliver _ _ x => some x
    | _ => none).toFinset

theorem mem_audience {x : User m} :
    x ∈ audience t ↔ ∃ a c, Query.deliver a c x ∈ t.log := by
  rw [audience,List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨r,mem,eq⟩
    cases r <;> try contradiction
    cases eq
    exact ⟨_,_,mem⟩
  rintro ⟨a,c,mem⟩
  exact ⟨_,mem,rfl⟩

def emptyReads (t : Transcript (User m)) : Finset (User m) :=
  univ.filter fun x ↦ (x,∅) ∈ Scan.leaks t.log

theorem mem_emptyReads {x : User m} :
    x ∈ emptyReads t ↔ Query.compromise x ∅ ∈ t.log := by
  simp only [emptyReads,mem_filter,mem_univ,true_and,Scan.mem_leaks]

theorem no_empty (vis : Visible t) : emptyReads t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨i,mem,_⟩ := vis x _ (mem_emptyReads.mp hx)
  exact notMem_empty _ mem

def allowance (p : 0 < h) (i : Slot q) (t : Transcript (User m)) :=
  (audience t ∪ emptyReads t).card + (audience t).card + 1 +
    (TracePlan.extra p i t).toRight.card

variable (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
include run

theorem blocked_le :
    (LeafChoice.blocked k t).card ≤ (audience t ∪ emptyReads t).card + 1 := by
  obtain ⟨_,v,_,_,_,seen⟩ := recipients run (audience t)
    (fun a c _ yes ↦ mem_audience.mpr ⟨a,c,yes⟩)
  apply le_trans _ (card_insert_le v.net.creator (audience t ∪ emptyReads t))
  apply card_le_card
  intro x hx
  obtain ⟨s,leak⟩ := LeafChoice.mem_exposed.mp (LeafChoice.blocked_subset k t hx)
  rcases eq_empty_or_nonempty s with rfl|some
  · exact mem_insert_of_mem (mem_union_right _ (mem_emptyReads.mpr leak))
  exact insert_subset_insert v.net.creator subset_union_left
    (seen x s leak some)

include hit

theorem old_le :
    (Cuts.old p i t).card ≤ (audience t).card + (TracePlan.extra p i t).toRight.card := by
  obtain ⟨_,v,log,_,writer,_⟩ := recipients run (audience t)
    (fun a c _ yes ↦ mem_audience.mpr ⟨a,c,yes⟩)
  have size := roster_rows run hit (insert v.net.creator (audience t)) (by
    intro a j pos _ up
    obtain ⟨hj,_,sent⟩ := update_of_log log pos up
    simpa only [sent,Action.author] using writer j hj)
  have sub : (chosen (required p i t)).toRight ⊆
      (roster i t).toRight ∪ (TracePlan.extra p i t).toRight := by
    intro j hj
    by_cases yes : Sum.inr j ∈ roster i t
    · exact mem_union_left _ (mem_toRight.mpr yes)
    exact mem_union_right _ (mem_toRight.mpr (mem_sdiff.mpr ⟨mem_toRight.mp hj,yes⟩))
  have bound := (card_le_card sub).trans (card_union_le ..)
  have count := size.trans (card_insert_le ..)
  have one : (Cuts.old p i t).card + 1 = (chosen (required p i t)).toRight.card :=
    card_erase_add_one (LeafChoice.self_row p i t)
  omega

theorem price_le (full : Cuts.Full p k i t) (low : allowance p i t ≤ d) :
    Cuts.price p k i t ≤ (q+1)^d := by
  apply (Cuts.edits_bound run hit full).trans
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  have first := blocked_le run
  have second := old_le run hit
  unfold Cuts.edits
  unfold allowance at low
  omega

theorem small_audience (vis : LocalPeers i t) (lit : Visible t)
    (few : 2 * (audience t).card + 1 ≤ d) : allowance p i t ≤ d := by
  rw [allowance,run.local_extra hit.2.2 vis,no_empty lit,union_empty]
  have zero : (∅ : Finset (Neighborhood.Coord m q)).toRight = ∅ := by ext; simp
  rw [zero,card_empty,add_zero,← two_mul]
  exact few

theorem local_iff (pos : 0 < k) (vis : LocalPeers i t) (low : allowance p i t ≤ d) :
    (Cuts.Full p k i t ∧ Cuts.price p k i t ≤ (q+1)^d) ↔
      ¬ Unseen i t ∧ ¬ Renewal.Discrepancy k i t := by
  rw [← not_or,← Renewal.initial_iff run pos hit,not_not,← run.local_full hit vis]
  exact ⟨And.left,fun full ↦ ⟨full,price_le run hit full low⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
