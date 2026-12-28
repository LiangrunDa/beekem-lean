module

public import Proofs.BeeKEM.PPT.Frontier.RankChance
public import Proofs.BeeKEM.PPT.Frontier.RankCount

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Finset
open Lottery.Retry (hits)

open Classical in
noncomputable def solutions (X Y : Finset (User M)) : Finset (Labels M) :=
  univ.filter (clears X Y)

theorem rich (X Y : Finset (User M)) (free : Disjoint X Y) :
    Fintype.card (Labels M) ≤ (2 * Separator.fee X Y) * (solutions X Y).card := by
  have bound : 2*((M+1)*(M+1)) ≤ 2 ^ span M := Nat.le_pow_clog (by decide) _
  convert abundant X Y free bound using 1
  congr 2
  ext
  simp [solutions,clears]

variable {i : Wide.Slot Q} {x : Transcript (User M)} {d : Nat} {hh : 0 < h}

theorem frequency (ok : Fits hh k i x d) :
    Lottery.Retry.Dense (4*d) (probe hh k i x d) := by
  classical
  let U := solutions (Cuts.initial hh i x) (LeafChoice.blocked k x)
  let R := solutions (Cuts.old hh i x) (Cuts.held k i x)
  let E := labels M Q
  have sub : U ×ˢ R ⊆ (hits (probe hh k i x d)).map E.toEmbedding := by
    intro p mem
    obtain ⟨u,r⟩ := mem_product.mp mem
    refine mem_map.mpr ⟨E.symm p,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply _⟩
    rw [probe_iff,show labels M Q (E.symm p) = p from E.apply_symm_apply _]
    exact ⟨ok,(mem_filter.mp u).2,(mem_filter.mp r).2⟩
  have count := card_le_card sub
  rw [card_map,card_product] at count
  have c : 2 ^ width M Q = Fintype.card (Labels M) * Fintype.card (Labels Q) := by
    rw [← Fintype.card_prod, ← Fintype.card_congr E,Fintype.card_fin]
  have upper : (2 * Cuts.firstCost hh k i x * U.card) * (2 * Cuts.rowCost hh k i x * R.card)
      = 4 * Cuts.price hh k i x * (U.card * R.card) := by
    rw [Cuts.price]
    ring
  unfold Lottery.Retry.Dense
  refine c.le.trans ?_
  refine (Nat.mul_le_mul (rich _ _ ok.1.initial_clear) (rich _ _ ok.1.row_clear)).trans ?_
  unfold U R at upper
  unfold Cuts.firstCost Cuts.rowCost at upper
  rw [upper]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ok.2) count

theorem hit_iff (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (x : Transcript (User M)) (d : Nat) :
    (∃ j, probe hh k i x d j = true) ↔ Fits hh k i x d := by
  constructor
  · rintro ⟨j,yes⟩
    exact ((probe_iff ..).mp yes).1
  intro ok
  have pos : 0 < 4*d * (hits (probe hh k i x d)).card :=
    lt_of_lt_of_le (Nat.pow_pos (by decide)) (frequency ok)
  obtain ⟨j,yes⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  exact ⟨j,(mem_filter.mp yes).2⟩

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
