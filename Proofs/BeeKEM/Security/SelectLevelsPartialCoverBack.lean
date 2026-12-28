module

public import Proofs.BeeKEM.Security.SelectLevelsPartialCoverTransport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover

open Finset

variable {X β : Type} {P : X → Prop} {rel : β → X → Prop} {B s n : Nat}

theorem Directory.batch (ok : Directory P rel n) (pos : 0 < B) (le : n ≤ B) (size : 0 < s) :
    Batch P rel B s := by
  classical
  obtain ⟨f,hit⟩ := ok
  intro J inside count
  let H := fun c ↦ J.filter (rel c)
  have cost : Cost H J B := by
    refine ⟨univ.image f,card_image_le.trans (by simpa only [card_univ,Fintype.card_fin] using le),
      fun x mem ↦ ?_⟩
    obtain ⟨j,good⟩ := hit x (inside x mem)
    exact mem_biUnion.mpr ⟨f j,mem_image_of_mem _ (mem_univ _),mem_filter.mpr ⟨mem,good⟩⟩
  obtain ⟨c,num⟩ := cost.share pos size J (Subset.refl J) count
  exact ⟨c,J ∩ H c,inter_subset_left,num,fun _ mem ↦ (mem_filter.mp (mem_inter.mp mem).2).2⟩

theorem Directory.individual (ok : Directory P rel n) : ∀ x, P x → ∃ c, rel c x := by
  obtain ⟨_,all⟩ := ok
  intro x yes
  obtain ⟨_,valid⟩ := all x yes
  exact ⟨_,valid⟩

theorem Batch.down {Q : X → Prop} (ok : Batch P rel B s) (le : ∀ x, Q x → P x) :
    Batch Q rel B s :=
  fun J sub ↦ ok J (fun x mem ↦ le x (sub x mem))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.PartialCover
