module

public import Proofs.BeeKEM.PPT.Frontier.AfterDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset
open Cover (touched)
open Neighborhood (Coord)

def pending {U : Type} : Query U → Bool
  | .compromise _ s => decide (s = ∅)
  | _ => false

def remaining {M : Nat} (t : Transcript (User M)) := (t.log.dropWhile pending).length

variable {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}

private theorem query_split {U : Type} {q : Query U} {l : List (Query U)} (mem : q ∈ l) :
    q ∈ l.dropWhile pending ∨ ∃ u, q = .compromise u ∅ ∧ q ∈ l.takeWhile Porch.early := by
  induction l with
  | nil => simp at mem
  | cons p l ih =>
    by_cases head : pending p = true
    · obtain ⟨u,rfl⟩ : ∃ u, p = .compromise u ∅ := by
        cases p <;> simp [pending] at head ⊢
        exact head
      rw [List.dropWhile_cons_of_pos head,List.takeWhile_cons_of_pos rfl]
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Or.inr ⟨u,rfl,List.mem_cons_self⟩
      rcases ih tail with hit | ⟨v,eq,seen⟩
      · exact Or.inl hit
      exact Or.inr ⟨v,eq,List.mem_cons_of_mem _ seen⟩
    · exact Or.inl (by rwa [List.dropWhile_cons_of_neg head])

private theorem touched_split {c : Coord M Q} (mem : c ∈ touched i t.log) :
    c ∈ touched i (t.log.dropWhile pending) ∨ ∃ u, c = .inl u ∧ Porch.Visited t u := by
  obtain ⟨p,hit,eq⟩ := (Cover.mem_touched ..).mp mem
  rcases query_split hit with later | ⟨u,rfl,early⟩
  · exact Or.inl ((Cover.mem_touched ..).mpr ⟨p,later,eq⟩)
  exact Or.inr ⟨u,(Option.some.inj eq).symm,early⟩

private theorem suffix_card (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) :
    ((Cuts.initial hh i t).card + (rest k t).card) +
      ((Cuts.old hh i t).card + (Cuts.held k i t).card) ≤
        (touched i (t.log.dropWhile pending)).card := by
  let T := touched i (t.log.dropWhile pending)
  have sub : rest k t ⊆ LeafChoice.blocked k t := filter_subset _ _
  have clear := ok.initial_clear.mono_right sub
  have first : Cuts.initial hh i t ∪ rest k t ⊆ T.toLeft := by
    intro u mem
    have all := Cuts.first_union run hit ((union_subset_union (Subset.refl _) sub) mem)
    rcases touched_split (mem_toLeft.mp all) with later | ⟨v,eq,seen⟩
    · exact mem_toLeft.mpr later
    obtain rfl := Sum.inl.inj eq
    rcases mem_union.mp mem with yes | no
    · exact (disjoint_left.mp ok.initial_clear yes (visited_blocked hp seen)).elim
    exact ((free_iff ..).mp (mem_filter.mp no).2 seen).elim
  have rows : Cuts.old hh i t ∪ Cuts.held k i t ⊆ T.toRight := by
    intro j mem
    rcases touched_split (mem_toRight.mp (Cuts.row_union run hit mem)) with later | ⟨u,eq,_⟩
    · exact mem_toRight.mpr later
    contradiction
  rw [← card_union_of_disjoint clear,← card_union_of_disjoint ok.row_clear,
    ← card_toLeft_add_card_toRight (u := touched i (t.log.dropWhile pending))]
  exact Nat.add_le_add (card_le_card first) (card_le_card rows)

private theorem price_of_suffix (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) {N : Nat}
    (bound : (touched i (t.log.dropWhile pending)).card ≤ N) :
    price hh k i t ≤ 2 ^ N := by
  have le := (suffix_card hp run hit ok).trans bound
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_two_pow ..)

theorem price_length (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) :
    price hh k i t ≤ 2 ^ remaining t :=
  price_of_suffix hp run hit ok (Cover.count i _)

theorem price_marked (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t) :
    price hh k i t ≤ 2 ^ (remaining t - 2) := by
  apply price_of_suffix hp run hit ok
  obtain ⟨x,c,ask⟩ := hit.2.1
  obtain ⟨y,up⟩ := hit.2.2
  rcases query_split ask with ask | ⟨_,eq,_⟩
  · rcases query_split up with up | ⟨_,eq,_⟩
    · exact Nat.le_sub_of_add_le (Cover.count_marked i _ x y c ask up)
    contradiction
  contradiction

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
