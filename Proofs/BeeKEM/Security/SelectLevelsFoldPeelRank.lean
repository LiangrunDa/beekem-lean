module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPeelSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching

open Finset

variable {X V : Type} {A : Finset X} {e d : Nat} {R : V → Bool → X → Prop}
    {D : Finset (V → Bool)} {x : X} {v : V} {b : Bool}

namespace Removal

open Components (graph consistent)
variable {G : V → V → Prop} {w : V} {f : V → Bool} {S T : Finset V}
    {l : Nat}

def Ranked (G : V → V → Prop) (S : Finset V) (l : Nat) :=
  ∃ r : V → Nat, (∀ v ∈ S, r v ≤ S.card) ∧
    ∀ v ∈ S, ∃ b, 2^(neighbors G (S.filter fun w ↦ r w ≤ r v) v b).card ≤ l

theorem Ranked.light (ranks : Ranked G S l) : Light G S l := by
  obtain ⟨r,_,ok⟩ := ranks
  intro T sub yes
  obtain ⟨v,m,top⟩ := exists_max_image T r yes
  obtain ⟨b,le⟩ := ok v (sub m)
  have inc : T ⊆ S.filter (fun w ↦ r w ≤ r v) :=
    fun _ h ↦ mem_filter.mpr ⟨sub h,top _ h⟩
  exact ⟨v,m,b,(Nat.pow_le_pow_right (by decide : 0 < 2)
    (card_le_card (neighbors_mono inc v b))).trans le⟩

theorem Light.ranked (light : Light G S l) : Ranked G S l := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases yes : S.Nonempty
    · obtain ⟨v,hv,b,few⟩ := light S Subset.rfl yes
      obtain ⟨r,small,ok⟩ := ih _ (erase_ssubset hv) (light.weaken (erase_subset v S))
      let t := fun x ↦ if x = v then S.card else r x
      have lt {x : V} (mem : x ∈ S) (ne : x ≠ v) : t x < S.card := by
        unfold t
        rw [ite_eq_right ne]
        exact lt_of_le_of_lt (small x (mem_erase.mpr ⟨ne,mem⟩)) (card_erase_lt_of_mem hv)
      refine ⟨t,?_,?_⟩
      · intro x mem
        by_cases eq : x = v
        · simp [t,eq]
        exact (lt mem eq).le
      intro x mem
      by_cases eq : x = v
      · subst x
        exact ⟨b,(Nat.pow_le_pow_right (by decide : 0 < 2)
          (card_le_card (neighbors_mono (filter_subset _ S) v b))).trans few⟩
      obtain ⟨c,le⟩ := ok x (mem_erase.mpr ⟨eq,mem⟩)
      have sub : S.filter (fun w ↦ t w ≤ t x) ⊆
          (S.erase v).filter (fun w ↦ r w ≤ r x) := by
        intro w hw
        obtain ⟨m,h⟩ := mem_filter.mp hw
        have ne : w ≠ v := by
          rintro rfl
          exact (lt mem eq).not_ge (by simpa [t] using h)
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,m⟩,by simpa [t,ne,eq] using h⟩
      exact ⟨c,(Nat.pow_le_pow_right (by decide : 0 < 2)
        (card_le_card (neighbors_mono sub x c))).trans le⟩
    exact ⟨fun _ ↦ 0,fun _ _ ↦ Nat.zero_le _,fun x mem ↦ (yes ⟨x,mem⟩).elim⟩

theorem ranked_iff : Ranked G S l ↔ Light G S l := ⟨Ranked.light,Light.ranked⟩

end Removal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Branching
