module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchMass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

def Exact (g : Request m q) (k : Nat) (M : ArrayAt m q) (t : Transcript (User m)) :=
  ∀ i, g i t → Matches (M i) k i t

theorem exact_iff : Exact g k M t ↔ covers g k 0 M t := by
  unfold Exact covers
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [all_right]
  simp only [Nat.le_zero,card_eq_zero,← Finset.not_nonempty_iff_eq_empty,Finset.Nonempty,not_exists,sound_at]

theorem agrees (yes : Exact g k M t) (h : child g k p a v t) : M a.1 a.2.1 a.2.2 = v := by
  cases v
  · exact (yes _ h.2.1).2 _ _ h.2.2
  exact (yes _ h.2.1).1 _ _ h.2.2

theorem lower {I : Type} (tree : Fork g k R live d p)
    (witness : ∀ f, live f → nonempty f)
    (A : I → ArrayAt m q) (S : Finset I)
    (cover : ∀ t, p t → ∃ n ∈ S, Exact g k (A n) t) :
    2^d ≤ S.card := by
  classical
  induction d generalizing S p with
  | zero =>
    obtain ⟨t,hit⟩ := witness _ tree
    obtain ⟨n,mem,_⟩ := cover _ hit
    exact card_pos.mpr ⟨n,mem⟩
  | succ d ih =>
    obtain ⟨i,fan⟩ := tree
    obtain ⟨x,_,j,deep⟩ := fan ∅ (by simp)
    let C (v : Bool) := S.filter fun n ↦ A n i x j = v
    have each (v : Bool) : 2^d ≤ (C v).card := by
      refine ih (deep v) _ ?_
      intro t hit
      obtain ⟨n,mem,ok⟩ := cover t hit.1
      exact ⟨n,mem_filter.mpr ⟨mem,agrees ok hit⟩,ok⟩
    have dis : Disjoint (C true) (C false) := by
      refine disjoint_left.mpr fun n yes no ↦ ?_
      exact Bool.noConfusion ((mem_filter.mp yes).2.symm.trans (mem_filter.mp no).2)
    rw [pow_succ,Nat.mul_two]
    apply (Nat.add_le_add (each true) (each false)).trans
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

def focus (i : Slot q) : Request m q := fun j _ ↦ i = j

theorem single_lower (tree : Fork (focus i) k R nonempty d p)
    (B : Fin N → Table m q) (good : ∀ t, p t → ∃ j, Matches (B j) k i t) :
    2^d ≤ N := by
  rw [← Fintype.card_fin N,← card_univ]
  refine lower tree (fun _ ↦ id) (fun j _ ↦ B j) _ ?_
  intro t hit
  obtain ⟨j,yes⟩ := good t hit
  exact ⟨j,mem_univ _,fun d eq ↦ (show i = d from eq) ▸ yes⟩

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
