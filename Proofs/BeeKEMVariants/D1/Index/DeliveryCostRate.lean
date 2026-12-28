module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostRoutes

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

noncomputable def rate (W : Wire P) (n : ℕ) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) : Rates Q M := fun q a ↦
  8000 * Meta.due tr n key group main aux q a +
    8151 * selected tr sites us W n key group main aux q a

noncomputable def most (W : Wire P) (n : ℕ) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) : Rates Q M := fun q a ↦
  (packets tr.anchor (bundle tr W n key group main aux q a)).toFinset.sup (copies sites us)

theorem copies_most {v : Frame M} (mem : v ∈ bundle tr W n key group main aux q a) :
    copies sites us (Meta.encode tr.anchor v) ≤ most tr sites us W n key group main aux q a :=
  Finset.le_sup (f := copies sites us) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,mem,rfl⟩))

theorem most_le (unique : ∀ y ∈ sites, (us y).Nodup) (W : Wire P) (n : ℕ) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) (q : Fin Q) (a : Variants.C1.Event (Fin M)) :
    most tr sites us W n key group main aux q a ≤ sites.card :=
  Finset.sup_le fun u _ ↦ copies_le sites us unique u

theorem rate_sum (le : n ≤ Q) (W : Wire P) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) :
    Meta.accumulate tr n (rate tr sites us W n key group main aux) =
      8000 * Meta.accumulate tr n (Meta.due tr n key group main aux) +
      8151 * Meta.accumulate tr n (selected tr sites us W n key group main aux) := by
  unfold rate
  rw [Meta.sum_both tr _ _ le,sum_factor tr le,sum_factor tr le]

theorem rate_le (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) {c R : ℕ}
    (cap : ∀ v ∈ bundle tr W n key group main aux q a, copies sites us (Meta.encode tr.anchor v) ≤ c)
    (limit : Meta.due tr n key group main aux q a ≤ R) :
    rate tr sites us W n key group main aux q a ≤ (8000+8151*c) * R := by
  rw [rate,Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ limit) (Nat.mul_le_mul_left _
    ((selected_le tr sites us honest ok pub cap).trans (Nat.mul_le_mul_left _ limit)))

theorem rate_bound (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) {R : ℕ}
    (limit : Meta.due tr n key group main aux q a ≤ R) :
    rate tr sites us W n key group main aux q a ≤
      (8000+8151 * most tr sites us W n key group main aux q a) * R :=
  rate_le tr sites us honest ok pub (fun _ h ↦ copies_most tr sites us h) limit

theorem rate_exact (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (pub : tr.Posted q a) {c : ℕ}
    (exactly : ∀ v ∈ bundle tr W n key group main aux q a, copies sites us (Meta.encode tr.anchor v) = c) :
    rate tr sites us W n key group main aux q a =
      (8000+8151*c) * Meta.due tr n key group main aux q a := by
  rw [rate,Nat.add_mul,Nat.mul_assoc,selected_eq tr sites us honest ok pub exactly]

end BeeKEMVariants.Dynamic.Delivery.Accounting
