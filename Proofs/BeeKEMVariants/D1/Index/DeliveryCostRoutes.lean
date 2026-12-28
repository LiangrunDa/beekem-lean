module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostCopies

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

variable (sites : Finset (Fin M)) (us : Fin M → List Word)

def copies (u : Word) := ∑ x ∈ sites, (us x).count u

def traffic := ∑ x ∈ sites, lengthBits (us x)

def expense (anchor : Fin M) (v : Frame M) :=
  copies sites us (Meta.encode anchor v) * (Meta.encode anchor v).length

noncomputable def selected (W : Wire P) (n : ℕ) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) : Rates Q M :=
  piece tr W n key group main aux (expense sites us tr.anchor)

theorem rollup (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    {auth : Fin M → Meta.Auth M}
    (legit : ∀ y ∈ sites, ∀ u ∈ us y,
      Authenticated (Meta.Produced tr W n key group main aux) y (auth y) group u) :
    Meta.accumulate tr n (selected tr sites us W n key group main aux) = traffic sites us := by
  induction sites using Finset.induction_on with
  | empty =>
    rw [show traffic ∅ us = 0 by simp [traffic],← silent tr n]
    apply sum_congr tr le
    intro q _ a _
    unfold selected expense
    simp only [piece,copies,Finset.sum_empty,Nat.zero_mul,zeros]
  | @insert y s miss ih =>
    have add : expense (insert y s) us tr.anchor =
        fun v ↦ weighted tr.anchor (us y) v + expense s us tr.anchor v := by
      funext v
      simp only [expense,copies,weighted,Finset.sum_insert miss,Nat.add_mul]
    rw [show traffic (insert y s) us = lengthBits (us y) + traffic s us from Finset.sum_insert miss,
      selected,add,weighed_add tr le,receipt tr le honest ok (legit y (Finset.mem_insert_self y s))]
    exact congrArg _ (ih fun w h ↦ legit w (Finset.mem_insert_of_mem h))

theorem copies_le (unique : ∀ y ∈ sites, (us y).Nodup) (u : Word) :
    copies sites us u ≤ sites.card := by
  calc
    _ ≤ ∑ _y ∈ sites, 1 :=
      Finset.sum_le_sum fun y h ↦ List.nodup_iff_count_le_one.mp (unique y h) u
    _ = _ := by simp

theorem selected_le (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) {c : ℕ}
    (cap : ∀ v ∈ bundle tr W n key group main aux q a, copies sites us (Meta.encode tr.anchor v) ≤ c) :
    selected tr sites us W n key group main aux q a ≤
      c * Meta.due tr n key group main aux q a := by
  rw [← piece_price tr honest ok pub n group main aux,selected,piece,piece,← List.sum_map_mul_left]
  exact List.sum_le_sum fun v h ↦ Nat.mul_le_mul_right _ (cap v h)

theorem selected_eq (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) {c : ℕ}
    (exactly : ∀ v ∈ bundle tr W n key group main aux q a, copies sites us (Meta.encode tr.anchor v) = c) :
    selected tr sites us W n key group main aux q a =
      c * Meta.due tr n key group main aux q a := by
  rw [← piece_price tr honest ok pub n group main aux,selected,piece,piece,← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left fun v h ↦ congrArg (fun k ↦ k*(Meta.encode tr.anchor v).length) (exactly v h)

end BeeKEMVariants.Dynamic.Delivery.Accounting
