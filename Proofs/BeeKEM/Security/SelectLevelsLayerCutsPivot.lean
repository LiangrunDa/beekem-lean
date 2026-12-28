module

public import Proofs.BeeKEM.Security.SelectLevelsTurnsAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Separator (Order orders fee)

variable {A B : Separator.Row m} {x y : User m} {p : Order m}

def pivots (A B : Separator.Row m) (x : User m) : Finset (Order m) :=
  univ.filter fun p ↦ (∀ a ∈ A, p a < p x) ∧ (∀ b ∈ B, p x ≤ p b)

theorem mem_pivots : p ∈ pivots A B x ↔
    (∀ a ∈ A, p a < p x) ∧ (∀ b ∈ B, p x ≤ p b) := by simp [pivots]

theorem pivot_union (free : Disjoint A B) (live : B.Nonempty) :
    B.biUnion (pivots A B) = orders (A ∪ B) A := by
  ext p
  rw [mem_biUnion,Separator.mem_orders]
  constructor
  · rintro ⟨x,_,good⟩
    obtain ⟨lo,hi⟩ := mem_pivots.mp good
    refine ⟨⟨(p x).val,Nat.lt_succ_of_lt (p x).isLt⟩,(Separator.of_inter free).mpr
      ⟨fun u mem ↦ Separator.mem_first.mpr (lo u mem),?_⟩⟩
    exact disjoint_left.mpr fun u mem bad ↦ (hi u bad).not_gt (Separator.mem_first.mp mem)
  rintro ⟨k,eq⟩
  obtain ⟨lo,hi⟩ := (Separator.of_inter free).mp eq
  obtain ⟨x,mem,least⟩ := B.exists_min_image p live
  have bound : k.val ≤ (p x).val := le_of_not_gt fun lt ↦
    disjoint_left.mp hi (Separator.mem_first.mpr lt) mem
  exact ⟨x,mem,mem_pivots.mpr ⟨fun _ hu ↦ (Separator.mem_first.mp (lo hu)).trans_le bound,least⟩⟩

theorem compare_pivots (free : Disjoint A B) (left : x ∈ B) (right : y ∈ B) :
    (pivots A B x).card ≤ (pivots A B y).card := by
  let f := Equiv.swap x y
  have stable (u : User m) (mem : u ∈ A) : f u = u :=
    Equiv.swap_apply_of_ne_of_ne (fun eq ↦ disjoint_left.mp free mem (eq.symm ▸ left))
      (fun eq ↦ disjoint_left.mp free mem (eq.symm ▸ right))
  have maps (u : User m) (mem : u ∈ B) : f u ∈ B := by
    by_cases l : u = x
    · simpa [f,l] using right
    by_cases r : u = y
    · simpa [f,r] using left
    rwa [show f u = u from Equiv.swap_apply_of_ne_of_ne l r]
  refine card_le_card_of_injOn (fun p : Order m ↦ f.trans p) ?_ ?_
  · intro p mem
    obtain ⟨lo,hi⟩ := mem_pivots.mp mem
    apply mem_pivots.mpr
    have eq : f y = x := Equiv.swap_apply_right x y
    simp only [Equiv.trans_apply,eq]
    exact ⟨fun u hu ↦ (stable u hu).symm ▸ lo u hu,fun u hu ↦ hi _ (maps u hu)⟩
  intro p _ r _ eq
  apply Equiv.ext
  intro u
  obtain ⟨a,rfl⟩ := f.surjective u
  exact DFunLike.congr_fun eq a

theorem pivot_count (free : Disjoint A B) (mem : x ∈ B) :
    fee A B * (B.card * (pivots A B x).card) = Fintype.card (Order m) := by
  have apart : (B : Set (User m)).PairwiseDisjoint (pivots A B) := by
    intro u hu v hv ne
    exact disjoint_left.mpr fun p left right ↦ ne (p.injective
      (le_antisymm ((mem_pivots.mp left).2 v hv) ((mem_pivots.mp right).2 u hu)))
  have eq := Separator.count (show A ⊆ A ∪ B from subset_union_left)
  rw [card_union_of_disjoint free,← pivot_union free ⟨_,mem⟩,card_biUnion apart] at eq
  simp only [fee,← eq]
  congr 1
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hu ↦ le_antisymm (compare_pivots free mem hu)
    (compare_pivots free hu mem)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
