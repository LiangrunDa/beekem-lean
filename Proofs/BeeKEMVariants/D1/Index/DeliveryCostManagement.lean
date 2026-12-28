module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostTargetSum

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

theorem price_all (le : n ≤ Q) (group : Word) (aux : Meta.Tags M) (p : Head.Note (Fin M) Unit) :
    Meta.fee tr n group aux p ≤
      Meta.ceiling tr n group aux + excess p * (3 * Meta.width (Meta.maxAux M n)) := by
  unfold Meta.fee
  split
  · rename_i mem
    have high := Meta.surcharge_max group aux mem
    obtain ⟨y,_,hit⟩ := List.mem_flatMap.mp mem
    have small := Meta.aux_upper tr le hit group (aux p.signer p.seq)
    have count : 5+3*p.body.length ≤ 17 + excess p*3 := by unfold excess; omega
    have bound := Nat.add_le_add high (Nat.mul_le_mul count small)
    rw [Nat.add_mul 17,Nat.mul_assoc (excess p),← Nat.add_assoc] at bound
    exact (Meta.bound_attach _ _ _ _ _).trans bound
  exact Nat.zero_le _

theorem invoice_all (le : n ≤ Q) (i : ℕ) (group : Word) (aux : Meta.Tags M) :
    Meta.incident tr n group aux i ≤
      (notes tr n i).length * Meta.ceiling tr n group aux +
      long tr n i * (3 * Meta.width (Meta.maxAux M n)) := by
  rw [Meta.incident,← notes_cost]
  let cap := Meta.ceiling tr n group aux
  let b := 3 * Meta.width (Meta.maxAux M n)
  let actual := notes tr n i
  calc
    _ ≤ (actual.map fun p ↦ cap + excess p * b).sum :=
      List.sum_le_sum fun p _ ↦ price_all tr le group aux p
    _ = _ := by
      rw [List.sum_map_add,List.sum_map_mul_right]
      simp only [List.map_const',List.sum_replicate,smul_eq_mul]
      rfl

noncomputable def general (n : ℕ) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) : Rates Q M := fun q a ↦
  let N := (tr.frame q).n
  let i := (tr.idx q).state.hist.rank
  Meta.capacity M q.val key.width (bits z) (25+5*Meta.peak tr q a) (N-1) a.row.isSome
      group (Meta.tagAt tr main q a) +
    ((N + (Meta.outside tr n i).card + special a) * Meta.ceiling tr n group aux +
      long tr n i * (3 * Meta.width (Meta.maxAux M n)))

theorem due_all (le : n ≤ Q) (prior : q.val < n) (pub : tr.Posted q a)
    (key : Code Word) (group : Word) (main aux : Meta.Tags M) :
    Meta.due tr n key group main aux q a ≤ general tr n key group main aux q a :=
  Nat.add_le_add (Meta.capacity_concurrent tr pub _ _ _)
    ((invoice_all tr le _ _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (count_bound tr le prior pub)) _))

end BeeKEMVariants.Dynamic.Delivery.Accounting
