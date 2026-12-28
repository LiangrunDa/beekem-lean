module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostBundle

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

abbrev Rates (Q M : ℕ) := Fin Q → Variants.C1.Event (Fin M) → ℕ

theorem sum_le {f g : Rates Q M} (le : n ≤ Q)
    (bounded : ∀ q : Fin Q, q.val < n → ∀ a, tr.Posted q a → f q a ≤ g q a) :
    Meta.accumulate tr n f ≤ Meta.accumulate tr n g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let j : Fin Q := ⟨n,le⟩
    rw [Meta.next_sum tr f j,Meta.next_sum tr g j]
    refine Nat.add_le_add (ih (Nat.le_of_succ_le le)
      (fun q lt ↦ bounded q (Nat.lt_succ_of_lt lt))) ?_
    cases hit : (tr.idx j).event (tr.cmd j) with
    | none => exact le_rfl
    | some a => exact bounded j (Nat.lt_succ_self n) a hit

theorem sum_congr {f g : Rates Q M} (le : n ≤ Q)
    (equal : ∀ q : Fin Q, q.val < n → ∀ a, tr.Posted q a → f q a = g q a) :
    Meta.accumulate tr n f = Meta.accumulate tr n g :=
  Nat.le_antisymm (sum_le tr le fun q h a p ↦ (equal q h a p).le)
    (sum_le tr le fun q h a p ↦ (equal q h a p).ge)

theorem sum_factor (le : n ≤ Q) (f : Rates Q M) (a : ℕ) :
    Meta.accumulate tr n (fun q e ↦ a*f q e) = a*Meta.accumulate tr n f := by
  induction n with
  | zero => simp [Meta.accumulate]
  | succ n ih =>
    let j : Fin Q := ⟨n,le⟩
    rw [Meta.next_sum tr _ j,Meta.next_sum tr f j,ih (Nat.le_of_succ_le le),Nat.mul_add]
    cases (tr.idx j).event (tr.cmd j) <;> simp [j]

noncomputable def piece (W : Wire P) (n : ℕ) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) (f : Frame M → ℕ) : Rates Q M :=
  fun q a ↦ ((bundle tr W n key group main aux q a).map f).sum

theorem split_total (le : n ≤ Q) (W : Wire P) (key : Code Word) (group : Word)
    (main aux : Meta.Tags M) (f : Frame M → ℕ) :
    Meta.accumulate tr n (piece tr W n key group main aux f) =
      Meta.accumulate tr n (fun q a ↦ f
        (Meta.message tr W q a key group (Meta.tagAt tr main q a))) +
      Head.Fan.cost (fun p ↦ f (Meta.letter (tr.base n).state group aux p))
        (Meta.allPapers tr n) := by
  let g := fun p ↦ f (Meta.letter (tr.base n).state group aux p)
  let primary := fun q a ↦ f (Meta.message tr W q a key group (Meta.tagAt tr main q a))
  let fees := fun i ↦ Head.Fan.cost g (notes tr n i)
  let extras := fun (q : Fin Q) (_ : Variants.C1.Event (Fin M)) ↦ fees (tr.idx q).state.hist.rank
  have split : piece tr W n key group main aux f = fun q a ↦ primary q a + extras q a := by
    funext q a
    simp only [piece,bundle,List.map_cons,List.sum_cons,List.map_map]
    rfl
  rw [split,Meta.sum_both tr primary extras le]
  apply congrArg (Nat.add (Meta.accumulate tr n primary))
  change Meta.accumulate tr n (fun q _ ↦ fees (tr.idx q).state.hist.rank) = _
  rw [← Meta.by_rank tr le fees,Meta.flatten_cost]
  simp only [fees,notes_cost]
  exact Head.Fan.total_cost _ _ _ _ _ (by rw [Meta.requests_run tr n le])

theorem piece_price (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) (n : ℕ) (group : Word) (main aux : Meta.Tags M) :
    piece tr W n key group main aux (fun v ↦ (Meta.encode tr.anchor v).length) q a =
      Meta.due tr n key group main aux q a := by
  have eq := bundle_price tr honest ok pub n group main aux
  rw [lengthBits,packets,List.map_map] at eq
  exact eq

end BeeKEMVariants.Dynamic.Delivery.Accounting
