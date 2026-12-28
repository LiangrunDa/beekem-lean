module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator.Paired

open Finset
open Storage.Personal (ways ways_eq prefixes)

variable {m q L : Nat}

variable {n : Nat} {T A V : Row m}

theorem trace (sub : A ⊆ T) (ok : A ⊆ V ∧ Disjoint V (T \ A)) : T ∩ V = A := by
  ext x
  constructor
  · intro h
    obtain ⟨ht,hv⟩ := mem_inter.mp h
    exact Classical.byContradiction fun no ↦ disjoint_left.mp ok.2 hv (mem_sdiff.mpr ⟨ht,no⟩)
  exact fun ha ↦ mem_inter.mpr ⟨sub ha,ok.1 ha⟩

theorem fee_complement {a : Nat} (mem : A ∈ T.powersetCard a) :
    fee A (T \ A) = T.card.choose a := by
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp mem
  rw [fee,card_sdiff_of_subset sub,Nat.add_sub_of_le (card_le_card sub),eq]

theorem lower (f : Fin n → Pair m q)
    (cover : ∀ d : Problem m q, Fits L d → ∃ j, Splits (f j) d)
    (d : Problem m q) (ok : Fits L d) : cost d ≤ n := by
  let U := d.1.1 ∪ d.1.2
  let V := d.2.1 ∪ d.2.2
  let g := fun j ↦ (U ∩ (f j).1,V ∩ (f j).2)
  have eq : U.card.choose d.1.1.card * V.card.choose d.2.1.card = cost d := by
    rw [show U.card = _ from card_union_of_disjoint ok.1,
      show V.card = _ from card_union_of_disjoint ok.2.1]
    rfl
  have sub : U.powersetCard d.1.1.card ×ˢ V.powersetCard d.2.1.card ⊆ univ.image g := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have small : fee X (U \ X) * fee Y (V \ Y) ≤ L := by
      rw [fee_complement hx,fee_complement hy,eq]
      exact ok.2.2
    obtain ⟨j,hj⟩ := cover ((X,U \ X),(Y,V \ Y))
      ⟨disjoint_left.mpr (fun _ x h ↦ (mem_sdiff.mp h).2 x),
       disjoint_left.mpr (fun _ y h ↦ (mem_sdiff.mp h).2 y),small⟩
    exact mem_image.mpr ⟨j,mem_univ _,Prod.ext (trace (mem_powersetCard.mp hx).1 hj.1)
      (trace (mem_powersetCard.mp hy).1 hj.2)⟩
  have le := (card_le_card sub).trans card_image_le
  rwa [card_product,card_powersetCard,card_powersetCard,eq,card_univ,Fintype.card_fin] at le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Separator.Paired
