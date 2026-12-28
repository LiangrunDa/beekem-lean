module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

theorem Light.cover (light : Light G S l) (R : V → Bool → X → Prop) :
    ∃ D : Finset (V → Bool), D.card ≤ S.card * l + 1 ∧
      ∀ x, consistent R x → respects R G x → ∃ f ∈ D, matchesOn R S f x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases non : S.Nonempty
    · obtain ⟨v,hv,b,low⟩ := light S Subset.rfl non
      obtain ⟨C,small,take⟩ := forced (R := R) S v b G
      obtain ⟨D,cheap,skip⟩ := ih _ (erase_ssubset hv) (light.weaken (erase_subset v S))
      refine ⟨C ∪ D.image (fallback v b),(card_union_le ..).trans
        ((Nat.add_le_add (small.trans low) (card_image_le.trans cheap)).trans_eq ?_),?_⟩
      · rw [← card_erase_add_one hv,add_mul,one_mul]
        omega
      intro x good adj
      by_cases yes : R v b x
      · obtain ⟨f,hf,ok⟩ := take x good adj yes
        exact ⟨f,mem_union.mpr (.inl hf),ok⟩
      obtain ⟨f,hf,ok⟩ := skip x good adj
      exact ⟨_,mem_union.mpr (.inr (mem_image_of_mem _ hf)),rest yes ok⟩
    refine ⟨{fun _ ↦ false},by simp,fun _ _ _ ↦ ⟨_,mem_singleton_self _,?_⟩⟩
    exact fun w mem ↦ (non ⟨w,mem⟩).elim

variable [Fintype V]

theorem Light.full (light : Light G univ l) (R : V → Bool → X → Prop) :
    ∃ D : Finset (V → Bool), D.card ≤ Fintype.card V * l + 1 ∧
      ∀ x, consistent R x → respects R G x → ∃ f ∈ D, fits R f x := by
  obtain ⟨D,le,ok⟩ := light.cover R
  refine ⟨D,le,fun x good adj ↦ ?_⟩
  obtain ⟨f,mem,h⟩ := ok x good adj
  exact ⟨f,mem,fun v ↦ h v (mem_univ _)⟩

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
