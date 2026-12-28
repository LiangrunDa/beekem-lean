module

public import Proofs.BeeKEM.PPT.Frontier.RepeatBits

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Neighborhood (Coord)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open Replay.Mixed (Seed Agrees)
open Cover (touched)

variable {M Q h : Nat}

private def fixed (h : Nat) (s : Finset (Coord M Q)) : Finset (Fin (width M Q h)) :=
  (s.toLeft.disjSum ((s.toRight ×ˢ (Finset.univ : Finset (Fin (length h)))).map
    finProdFinEquiv.toEmbedding)).map finSumFinEquiv.toEmbedding

private theorem fixed_card (h : Nat) (s : Finset (Coord M Q)) :
    (fixed h s).card = s.toLeft.card + s.toRight.card * length h := by
  unfold fixed width
  rw [Finset.card_map,Finset.card_disjSum,Finset.card_map,Finset.card_product,
    Finset.card_univ,Fintype.card_fin]

private theorem fixed_head (h : Nat) {s : Finset (Coord M Q)} {u : User M}
    (hu : u ∈ s.toLeft) : head Q h u ∈ fixed h s :=
  Finset.mem_map_of_mem _ (Finset.inl_mem_disjSum.mpr hu)

private theorem fixed_place {s : Finset (Coord M Q)} {j : Wide.Slot Q}
    (hj : j ∈ s.toRight) (l : Fin (length h)) : place M h j l ∈ fixed h s :=
  Finset.mem_map_of_mem _ (Finset.inr_mem_disjSum.mpr (Finset.mem_map_of_mem _
    (Finset.mem_product.mpr ⟨hj,Finset.mem_univ l⟩)))

private theorem witness (s : Finset (Coord M Q)) (F : Profile M Q) (cap : ∀ j, F.keep j ≤ h) :
    ∃ v : Bits (width M Q h), ∀ w : Bits (width M Q h), (∀ a ∈ fixed h s, w a = v a) →
      Agrees s F (seed M Q h w) := by
  have room : h < 2 ^ length h := Nat.le_pow_clog (by decide) (h+1)
  let depth (j : Wide.Slot Q) : Fin (2 ^ length h) := ⟨F.keep j,lt_of_le_of_lt (cap j) room⟩
  let block (j : Wide.Slot Q) := (rank (length h)).symm (depth j)
  let rest (p : Fin ((Q+1)*length h)) := Function.uncurry block (finProdFinEquiv.symm p)
  let v : Bits (width M Q h) := Fin.addCases F.initial rest
  refine ⟨v,fun w same ↦ ⟨fun u hu ↦ ?_, fun j hj ↦ ?_⟩⟩
  · exact (same _ (fixed_head h hu)).trans (Fin.addCases_left u)
  · have eq : w ∘ place M h j = block j := by
      funext l
      refine (same _ (fixed_place hj l)).trans ?_
      change Fin.addCases F.initial rest (Fin.natAdd (M+1) (finProdFinEquiv (j,l))) = block j l
      rw [Fin.addCases_right]
      unfold rest
      rw [Equiv.symm_apply_apply]
      rfl
    change min h (rank (length h) (w ∘ place M h j)).val = F.keep j
    rw [eq]
    unfold block
    rw [Equiv.apply_symm_apply]
    exact min_eq_right (cap j)

theorem dense (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (F : Profile M Q) (cap : ∀ j, F.keep j ≤ h)
    (ok : ∀ a : Seed M Q h, Agrees (touched i x.log) F a →
      (Evidence.byLog Q h k x).Valid (Replay.Mixed.encode i a)) :
    Lottery.Retry.Dense (price h i x) (probe h k i x) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨v,agrees⟩ := witness (touched i x.log) F cap
  rw [price,← fixed_card]
  refine FairRows.dense _ _ v fun w same ↦ (probe_iff k i x _).mpr ?_
  rw [sheet,Equiv.symm_apply_apply]
  exact ok _ (agrees w same)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits
