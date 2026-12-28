module

public import Proofs.BeeKEM.PPT.Frontier.AfterBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.After

open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Finset
open Lottery.Retry (hits)
open Lottery.AddressSampler (rank)
open Ranking (labels solutions rich)

variable {M Q h k d : Nat} {i : Wide.Slot Q} {t : Transcript (User M)} {hh : 0 < h}

theorem probe_iff (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (t : Transcript (User M)) (d : Nat) (j : Fin (2 ^ Ranking.width M Q)) :
    probe hh k i t d j = true ↔ Fits hh k i t d ∧
      Ranking.clears (Cuts.initial hh i t) (rest k t) (labels M Q j).1 ∧
      Ranking.clears (Cuts.old hh i t) (Cuts.held k i t) (labels M Q j).2 := by
  simp only [probe,decide_eq_true_eq]

theorem frequency (ok : Fits hh k i t d) :
    Lottery.Retry.Dense (4*d) (probe hh k i t d) := by
  classical
  let U := solutions (Cuts.initial hh i t) (rest k t)
  let R := solutions (Cuts.old hh i t) (Cuts.held k i t)
  let E := labels M Q
  have sub : U ×ˢ R ⊆ (hits (probe hh k i t d)).map E.toEmbedding := by
    intro p mem
    obtain ⟨u,r⟩ := mem_product.mp mem
    refine mem_map.mpr ⟨E.symm p,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply _⟩
    rw [probe_iff,show labels M Q (E.symm p) = p from E.apply_symm_apply _]
    exact ⟨ok,(mem_filter.mp u).2,(mem_filter.mp r).2⟩
  have count := card_le_card sub
  rw [card_map,card_product] at count
  have clear : Disjoint (Cuts.initial hh i t) (rest k t) :=
    ok.1.initial_clear.mono_right (filter_subset _ _)
  unfold Lottery.Retry.Dense
  calc
    2 ^ Ranking.width M Q = Fintype.card (Ranking.Labels M) * Fintype.card (Ranking.Labels Q) := by
      rw [← Fintype.card_prod,← Fintype.card_congr E,Fintype.card_fin]
    _ ≤ (2 * Separator.fee (Cuts.initial hh i t) (rest k t) * U.card) *
        (2 * Cuts.rowCost hh k i t * R.card) :=
      Nat.mul_le_mul (rich _ _ clear) (rich _ _ ok.1.row_clear)
    _ = 4 * price hh k i t * (U.card * R.card) := by rw [price]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ ok.2) count

theorem hit_iff (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (t : Transcript (User M)) (d : Nat) :
    (∃ j, probe hh k i t d j = true) ↔ Fits hh k i t d := by
  constructor
  · rintro ⟨j,yes⟩
    exact ((probe_iff ..).mp yes).1
  intro ok
  have pos : 0 < 4*d * (hits (probe hh k i t d)).card :=
    lt_of_lt_of_le (Nat.pow_pos (by decide)) (frequency ok)
  obtain ⟨j,yes⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  exact ⟨j,(mem_filter.mp yes).2⟩

theorem visited_blocked (hp : 1 ≤ k) {u : User M} (mem : Porch.Visited t u) :
    u ∈ LeafChoice.blocked k t := by
  rw [LeafChoice.blocked,mem_filter,and_iff_right (mem_univ _),← Bool.not_eq_true,
    Common.Pack.Labeling.permitted_initial]
  intro permitted
  have leak : Query.compromise u ∅ ∈ t.log :=
    (show t.log.takeWhile Porch.early <+: t.log from List.takeWhile_prefix Porch.early).subset mem
  have lower := permitted ∅ leak
  rw [TracePlan.no_later (by simp)] at lower
  exact hp.not_gt (Nat.lt_succ_of_le lower)

private theorem restrict_mask (t : Transcript (User M)) (i : Wide.Slot Q)
    (A : Finset (User M)) (J : Finset (Wide.Slot Q)) :
    restrict (free t) (Cuts.mask i A J) =
      Cuts.mask i (A.filter fun u ↦ free t u = true) J := by
  unfold restrict Cuts.mask
  congr 1
  funext u
  simp [Bool.and_comm]

private theorem restricted_iff (hp : 1 ≤ k) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) (A : Finset (User M)) (J : Finset (Wide.Slot Q)) :
    Covers (restrict (free t) (Cuts.mask i A J)) hh k i t ↔
      Cuts.Full hh k i t ∧ Cuts.initial hh i t ⊆ A ∧ Disjoint A (rest k t) ∧
      Cuts.old hh i t ⊆ J ∧ Disjoint J (Cuts.held k i t) := by
  rw [restrict_mask,Cuts.covered_iff run hit]
  constructor
  · rintro ⟨full,sub,clear,rows⟩
    refine ⟨full,sub.trans (filter_subset _ _),disjoint_left.mpr ?_,rows⟩
    intro u on bad
    obtain ⟨blocked,yes⟩ := mem_filter.mp bad
    exact disjoint_left.mp clear (mem_filter.mpr ⟨on,yes⟩) blocked
  rintro ⟨full,sub,clear,rows⟩
  refine ⟨full,?_,disjoint_left.mpr ?_,rows⟩
  · intro u mem
    exact mem_filter.mpr ⟨sub mem,(free_iff ..).mpr fun used ↦
      disjoint_left.mp full.initial_clear mem (visited_blocked hp used)⟩
  intro u on bad
  obtain ⟨mem,yes⟩ := mem_filter.mp on
  exact disjoint_left.mp clear mem (mem_filter.mpr ⟨bad,yes⟩)

theorem probe_covers (d : Nat) (j : Fin (2 ^ Ranking.width M Q)) (hp : 1 ≤ k)
    (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) :
    probe hh k i t d j = true ↔ price hh k i t ≤ d ∧
      ∃ a b, Covers (After.restrict (free t) (Ranking.mask i ((rank _).symm j) a b)) hh k i t := by
  rw [probe_iff]
  simp only [Ranking.mask,restricted_iff hp run hit]
  constructor
  · rintro ⟨⟨ok,le⟩,⟨a,sub,clear⟩,⟨b,old,other⟩⟩
    exact ⟨le,a,b,ok,sub,clear,old,other⟩
  rintro ⟨le,a,b,ok,sub,clear,old,other⟩
  exact ⟨⟨ok,le⟩,⟨a,sub,clear⟩,⟨b,old,other⟩⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.After
