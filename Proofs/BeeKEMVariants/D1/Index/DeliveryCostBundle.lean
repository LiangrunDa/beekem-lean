module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostLetters

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M z n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {W : Wire P} {key : Code Word}
    {group : Word} {main aux : Meta.Tags M}

theorem letter_actual (le : n ≤ Q) {i : ℕ} {f : Head.Note (Fin M) Unit}
    (mem : f ∈ notes tr n i) :
    Meta.Produced tr W n key group main aux
      (Meta.letter (tr.base n).state group aux f) := by
  obtain ⟨y,_,got⟩ := List.mem_flatMap.mp (notes_mem i tr n mem)
  obtain ⟨q,early,j,rs,touch,eq,rfl⟩ := Meta.inserted tr le _ got
  let note := Meta.issued tr q y rs
  have seen : note ∈ (Meta.afterStation tr q y).files := by rw [eq]; exact .head _
  refine .inr ⟨q,early,y,j,rs,touch,eq,?_⟩
  rw [Meta.letter,Meta.letter,Meta.stored_stable tr (show q.val+1 ≤ n from early) le
    (y := y) seen,← Meta.afterState,Meta.received_stable tr touch seen]

theorem letter_price (n i : ℕ) (group : Word) (aux : Meta.Tags M) :
    Meta.billed (tr.base n).state tr.anchor group aux (notes tr n i) =
      Meta.incident tr n group aux i := by
  rw [Meta.incident,← notes_cost]
  unfold Meta.billed Head.Fan.cost
  exact congrArg List.sum (List.map_congr_left fun _ h ↦
    (ite_eq_left (notes_mem i tr n h)).symm)

noncomputable def bundle (W : Wire P) (n : ℕ) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) (q : Fin Q) (a : Variants.C1.Event (Fin M)) : List (Frame M) :=
  Meta.message tr W q a key group (Meta.tagAt tr main q a) ::
    (notes tr n (tr.idx q).state.hist.rank).map (Meta.letter (tr.base n).state group aux)

theorem bundle_actual (le : n ≤ Q) (early : q.val < n) (pub : tr.Posted q a)
    {v : Frame M} (mem : v ∈ bundle tr W n key group main aux q a) :
    Meta.Produced tr W n key group main aux v := by
  rcases List.mem_cons.mp mem with rfl | tail
  · exact .inl ⟨q,early,a,pub,rfl⟩
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp tail
  exact letter_actual tr le h

theorem bundle_price (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) (n : ℕ) (group : Word) (main aux : Meta.Tags M) :
    lengthBits (packets tr.anchor (bundle tr W n key group main aux q a)) =
      Meta.due tr n key group main aux q a := by
  rw [Meta.due,← letter_price]
  simp only [bundle,lengthBits,packets,List.map_cons,List.sum_cons,List.map_map,Meta.length_exact,
    Meta.message_size tr honest pub ok]
  rfl

end BeeKEMVariants.Dynamic.Delivery.Accounting
