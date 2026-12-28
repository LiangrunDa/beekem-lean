module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleProof

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

theorem permutation (d k : ℕ) : ∃ σ : Equiv.Perm (Fin (columns d k)),
    (∀ f b, σ (row f b) = D1LocalShared.code f b) ∧
    ∀ i, rows d k i = D1LocalShared.table d k (σ i) := by
  by_cases nonempty : 0 < (2*d)^k
  · have size : Fintype.card (Descriptor d k) = Fintype.card (Fin (columns d k)) := by
      rw [descriptor_count,Fintype.card_fin,columns,max_eq_right nonempty]
    let f : Descriptor d k → Fin (columns d k) := fun x ↦ row x.1 x.2
    let g : Descriptor d k → Fin (columns d k) := fun x ↦ D1LocalShared.code x.1 x.2
    have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ eq ↦ Prod.ext (row_unique eq).1 (row_unique eq).2,size⟩
    have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ eq ↦ Prod.ext (code_injective eq).1 (code_injective eq).2,size⟩
    let σ := (Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg)
    have rel (x : Descriptor d k) : σ (f x) = g x :=
      congrArg (Equiv.ofBijective g hg) ((Equiv.ofBijective f hf).symm_apply_apply x)
    refine ⟨σ,fun x b ↦ rel (x,b),?_⟩
    intro i
    obtain ⟨x,rfl⟩ := hf.2 i
    rw [rel]
    exact (rows_at x.1 x.2).trans (table_at x.1 x.2).symm
  have zero := Nat.pow_eq_zero.mp (Nat.eq_zero_of_not_pos nonempty)
  have empty (j : Fin (2*d)) : False := by have := j.isLt; omega
  refine ⟨Equiv.refl _,fun f b ↦ (empty (symbols f b ⟨0,Nat.pos_of_ne_zero zero.2⟩)).elim,?_⟩
  intro i
  ext j
  exact (empty j).elim

theorem mass_eq (d k : ℕ) : mass (rows d k) = mass (D1LocalShared.table d k) := by
  obtain ⟨σ,_,eq⟩ := permutation d k
  unfold mass
  rw [← List.sum_toFinset _ (List.nodup_finRange _),← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  exact Fintype.sum_equiv σ _ _ fun i ↦ congrArg Finset.card (eq i)

theorem lengths (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    let old := build d k ++ privateSteps d k y ++ [lookup d k f b]
    let qs := requests d k y f b
    qs.length = old.length ∧ qs.length = 3+13*d+13*columns d k+mass (rows d k) ∧
      qs.length ≤ 3+13*d+(13+k)*columns d k ∧
      (execute (population d k) qs).hist.seen.card = 1+8*d+7*columns d k ∧
      ∀ init, List.IsPrefix init qs → Small (execute (population d k) init).hist := by
  have old := counts d k y f b
  have run := reached d k y f b
  have eq := script_length (calendar (population d k)) (rows d k) (reader d k) (choicesOf y) (row f b)
  rw [choice_count] at eq
  dsimp only
  rw [requests_eq]
  have same := mass_eq d k
  have size := rows_mass d k
  refine ⟨?_,?_,?_,run.count.trans ?_,run.small⟩
  · rw [old.1,eq,same]
    omega
  · omega
  · rw [Nat.add_mul]
    omega
  omega

end BeeKEMVariants.Dynamic.D1ReadySchedule
