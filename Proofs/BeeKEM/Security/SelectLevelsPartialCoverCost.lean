module

public import Proofs.BeeKEM.Security.SelectLevelsPartialCoverGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover

open Finset

variable {α β : Type} [DecidableEq α] {s a n p B L d : Nat}
    {D T : Finset α} {H : β → Finset α}

def Individual (H : β → Finset α) (D : Finset α) :=
  ∀ x ∈ D, ∃ c, x ∈ H c

def Cost (H : β → Finset α) (D : Finset α) (n : Nat) :=
  ∃ C : Finset β, C.card ≤ n ∧ D ⊆ C.biUnion H

def bound (B s d : Nat) := 8 * B * d + B * s

theorem of_individual (ok : Individual H D) : Cost H D D.card := by
  classical
  choose c good using fun x : D ↦ ok x x.property
  refine ⟨univ.image c,card_image_le.trans (by simp),fun x mem ↦ ?_⟩
  exact mem_biUnion.mpr ⟨_,mem_image_of_mem c (mem_univ ⟨x,mem⟩),good _⟩

theorem to_cover [Fintype β] (few : Fintype.card β < 2^s) (small : D.card < 2^d)
    (pos : 0 < B) (size : 0 < s) (ok : Individual H D) (share : Share H D B s) :
    Cost H D (bound B s d) := by
  classical
  have step : Progress H D (8*B) (B*s) := by
    intro Q sub many
    obtain ⟨c,hit⟩ := share_fraction (H := H) few pos many
      (fun J inside ↦ share J (inside.trans sub))
    exact ⟨c,hit.le⟩
  obtain ⟨C,le,left⟩ := near_cover (by positivity) (Nat.mul_pos pos size) step small
  have rest : Individual H (D \ C.biUnion H) :=
    fun x mem ↦ ok _ (mem_sdiff.mp mem).1
  obtain ⟨V,num,inc⟩ := of_individual rest
  refine ⟨C ∪ V,(card_union_le ..).trans (Nat.add_le_add le (num.trans left.le)),?_⟩
  intro x mem
  rw [union_biUnion,mem_union]
  exact or_iff_not_imp_left.mpr fun out ↦ inc (mem_sdiff.mpr ⟨mem,out⟩)

theorem Cost.individual (ok : Cost H D B) : Individual H D := by
  obtain ⟨C,_,sub⟩ := ok
  intro x mem
  obtain ⟨c,_,here⟩ := mem_biUnion.mp (sub mem)
  exact ⟨c,here⟩

theorem Cost.share (ok : Cost H D B) (pos : 0 < B) (size : 0 < s) : Share H D B s := by
  obtain ⟨C,le,sub⟩ := ok
  intro J inside count
  by_contra! few
  have cover : J ⊆ C.biUnion (fun c ↦ J ∩ H c) := by
    intro x mem
    obtain ⟨c,hit,yes⟩ := mem_biUnion.mp (sub (inside mem))
    exact mem_biUnion.mpr ⟨c,hit,mem_inter.mpr ⟨mem,yes⟩⟩
  have small := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ (s-1)
    fun c _ ↦ Nat.le_sub_one_of_lt (few c))
  rw [count] at small
  exact (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt size Nat.one_pos) pos).not_ge
    (small.trans (Nat.mul_le_mul_right _ le))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover
