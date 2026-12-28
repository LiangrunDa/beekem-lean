module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostCosts

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M z n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {A : Type}
    {tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A}
    {X : Embedding.Draws S z (Q*(M+1))} {W : Wire P} {key : Code Word}
    {group : Word} {main aux : Meta.Tags M}

variable {sites : Finset (Fin M)} {us : Fin M → List Word} {dev : Fin M → Site M}
    {f : Codec.Field key} {sent work : ℕ}
    (bill : Costs tr sites us dev W n key group main aux f sent work)

include bill

theorem Costs.one {y : Fin M} (hy : y ∈ sites) :
    let result := (dev y).result y f (bits z) group (us y)
    work + result.total ≤ 8000 * sent + 8151 * lengthBits (us y) + 3 + result.inside := by
  obtain ⟨_,report⟩ := (bill.loaded.atSite y hy).received
  dsimp only [Site.result]
  rw [report.inside]
  exact (Nat.add_le_add bill.send report.time).trans_eq (by simp only [Nat.add_assoc])

theorem Costs.many {c : ℕ} (bound : ∀ v, Meta.Produced tr W n key group main aux v →
    copies sites us (Meta.encode tr.anchor v) ≤ c) :
    work + receive sites us dev f (bits z) group ≤
      (8000+8151*c) * sent + 3 * sites.card + verify sites us dev f (bits z) group := by
  rw [Nat.add_mul,Nat.mul_assoc]
  exact bill.time.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 8151 (bill.whenBounded c bound)) _) _) _)

theorem Costs.noRepeat (unique : ∀ y ∈ sites, (us y).Nodup) :
    traffic sites us ≤ sites.card * sent ∧
    work + receive sites us dev f (bits z) group ≤
      (8000+8151*sites.card) * sent + 3 * sites.card + verify sites us dev f (bits z) group :=
  ⟨bill.whenBounded _ (fun _ _ ↦ copies_le sites us unique _),
    bill.many (fun _ _ ↦ copies_le sites us unique _)⟩

theorem Costs.singleCopy (once : ∀ v, Meta.Produced tr W n key group main aux v →
    copies sites us (Meta.encode tr.anchor v) = 1) :
    traffic sites us = sent ∧ work + receive sites us dev f (bits z) group ≤
      16151 * sent + 3 * sites.card + verify sites us dev f (bits z) group := by
  refine ⟨by simpa only [Nat.one_mul] using bill.whenExact 1 once,?_⟩
  exact bill.many (c := 1) fun v h ↦ (once v h).le

theorem Costs.sum (le : n ≤ Q) {budget : Rates Q M}
    (cap : ∀ q : Fin Q, q.val < n → ∀ a, tr.Posted q a →
      rate tr sites us W n key group main aux q a ≤ budget q a) :
    work + receive sites us dev f (bits z) group ≤
      Meta.accumulate tr n budget + 3 * sites.card + verify sites us dev f (bits z) group :=
  bill.time.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (bill.exactRates.le.trans (sum_le tr le cap)) _) _)

theorem Costs.chain (le : n ≤ Q) (seq : Meta.Sequential (tr.base n).state.hist) :
    work + receive sites us dev f (bits z) group ≤
      Meta.accumulate tr n (scaled (most tr sites us W n key group main aux)
        (ordinary tr key group main)) + 3 * sites.card + verify sites us dev f (bits z) group :=
  bill.sum le fun q prior a pub ↦ (bill.perPost q prior a pub).chain seq

theorem Costs.any (le : n ≤ Q) :
    work + receive sites us dev f (bits z) group ≤
      Meta.accumulate tr n (scaled (most tr sites us W n key group main aux)
        (concurrent tr n key group main aux)) + 3 * sites.card + verify sites us dev f (bits z) group :=
  bill.sum le fun q prior a pub ↦ (bill.perPost q prior a pub).any

end BeeKEMVariants.Dynamic.Delivery.Accounting
