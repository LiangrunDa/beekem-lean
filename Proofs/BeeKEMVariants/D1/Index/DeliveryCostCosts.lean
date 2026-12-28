module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostSites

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

variable (sites : Finset (Fin M)) (us : Fin M → List Word) (dev : Fin M → Site M)

structure Costs (W : Wire P) (n : ℕ) (key : Code Word) (group : Word) (main aux : Meta.Tags M)
    (f : Codec.Field key) (sent work : ℕ) : Prop where
  sentBits : sent = Meta.accumulate tr n (Meta.due tr n key group main aux)
  send : work ≤ 8000 * sent
  loaded : Receipts sites us dev (Meta.Produced tr W n key group main aux) f (bits z) group
  receivedBits : traffic sites us =
    Meta.accumulate tr n (selected tr sites us W n key group main aux)
  time : work + receive sites us dev f (bits z) group ≤
    8000 * sent + 8151 * traffic sites us + 3 * sites.card + verify sites us dev f (bits z) group
  exactRates : 8000 * sent + 8151 * traffic sites us =
    Meta.accumulate tr n (rate tr sites us W n key group main aux)
  whenBounded : ∀ c, (∀ v, Meta.Produced tr W n key group main aux v →
    copies sites us (Meta.encode tr.anchor v) ≤ c) → traffic sites us ≤ c * sent
  whenExact : ∀ c, (∀ v, Meta.Produced tr W n key group main aux v →
    copies sites us (Meta.encode tr.anchor v) = c) → traffic sites us = c * sent
  perPost : ∀ q : Fin Q, q.val < n → ∀ a, tr.Posted q a →
    PerPost tr sites us W n key group main aux q a

theorem costs (p : Frontier.Inputs S W m t r) (regular : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (raw : key.raw = id) (pos : 0 < key.width + bits z) (f : Codec.Field key) (le : n ≤ Q)
    (legit : Legit sites us dev (Meta.Produced tr W n key group main aux) group)
    {sent : ℕ} (sentBits : sent = Meta.accumulate tr n (Meta.due tr n key group main aux))
    (submitted : sent = Meta.submittedBits p tr X key n group main aux) :
    Costs tr sites us dev W n key group main aux f sent
      (Codec.submittedTicks f p tr X n group main aux) := by
  have send := Codec.submitted_bound f p tr regular honest raw ok pos n group main aux
  rw [← submitted] at send
  have sitesOK := receipts tr sites us dev p regular honest ok raw pos f legit
  have measured := rollup tr sites us le honest ok (auth := fun y ↦ (dev y).auth) legit
  refine ⟨sentBits,send,sitesOK,measured.symm,?_,?_,?_,?_,
    fun _ prior _ pub ↦ per_post tr sites us le honest ok group main aux prior pub⟩
  · exact (Nat.add_le_add send sitesOK.time).trans_eq (by simp only [Nat.add_assoc])
  · rw [rate_sum tr sites us le,sentBits,measured]
  · intro c cap
    rw [← measured,sentBits,← sum_factor tr le]
    exact sum_le tr le fun _ prior _ pub ↦ selected_le tr sites us honest ok pub
      fun v mem ↦ cap v (bundle_actual tr le prior pub mem)
  intro c exactCopies
  rw [← measured,sentBits,← sum_factor tr le]
  exact sum_congr tr le fun _ prior _ pub ↦ selected_eq tr sites us honest ok pub
    fun v mem ↦ exactCopies v (bundle_actual tr le prior pub mem)

end BeeKEMVariants.Dynamic.Delivery.Accounting
