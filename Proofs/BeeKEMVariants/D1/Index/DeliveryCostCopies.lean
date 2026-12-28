module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostOnce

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

def pick (x : Fin M) (u : Word) (v : Frame M) := if Meta.encode x v = u then 1 else 0

theorem raw_once (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    {x : Fin M} {auth : Meta.Auth M} {u : Word}
    (legit : Authenticated (Meta.Produced tr W n key group main aux) x auth group u) :
    Meta.accumulate tr n (piece tr W n key group main aux (pick tr.anchor u)) = 1 := by
  obtain ⟨v,made,verified⟩ := legit
  have encoded : Meta.encode tr.anchor v = u :=
    ((Meta.accept_iff _ _ _ _ _).mp verified).1.1.2
  rw [← once tr le made]
  apply sum_congr tr le
  intro q lt a pub
  apply congrArg List.sum
  refine List.map_congr_left fun w mem ↦ ?_
  have other := bundle_actual tr le lt pub mem
  have same : Meta.encode tr.anchor w = u ↔ address w = address v := by
    constructor
    · intro eq
      have left := (Meta.checked_iff tr.anchor u w).2 ⟨(Meta.produced_fit tr honest ok other).1,eq⟩
      have right := (Meta.checked_iff tr.anchor u v).2 ⟨(Meta.produced_fit tr honest ok made).1,encoded⟩
      exact congrArg address (Option.some.inj (left.symm.trans right))
    · intro eq
      rw [frame_unique tr other made eq,encoded]
  simp only [pick,same,mark]

def weighted (x : Fin M) (us : List Word) (v : Frame M) :=
  us.count (Meta.encode x v) * (Meta.encode x v).length

theorem weighted_cons (x : Fin M) (u : Word) (us : List Word) :
    weighted x (u :: us) = fun v ↦ weighted x us v + u.length * pick x u v := by
  funext v
  by_cases hit : Meta.encode x v = u
  · simp [weighted,pick,hit,Nat.add_mul]
  simp [weighted,pick,hit,Ne.symm hit]

theorem weighed_add (le : n ≤ Q) (W : Wire P) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) (f g : Frame M → ℕ) :
    Meta.accumulate tr n (piece tr W n key group main aux (fun v ↦ f v + g v)) =
      Meta.accumulate tr n (piece tr W n key group main aux f) +
      Meta.accumulate tr n (piece tr W n key group main aux g) := by
  rw [← Meta.sum_both tr _ _ le]
  exact sum_congr tr le fun _ _ _ _ ↦ List.sum_map_add

theorem weighed_mul (le : n ≤ Q) (W : Wire P) (key : Code Word)
    (group : Word) (main aux : Meta.Tags M) (c : ℕ) (f : Frame M → ℕ) :
    Meta.accumulate tr n (piece tr W n key group main aux (fun v ↦ c * f v)) =
      c * Meta.accumulate tr n (piece tr W n key group main aux f) := by
  rw [← sum_factor tr le]
  exact sum_congr tr le fun _ _ _ _ ↦ List.sum_map_mul_left _ _ _

theorem receipt (le : n ≤ Q) (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    {x : Fin M} {auth : Meta.Auth M} {us : List Word}
    (legit : ∀ u ∈ us, Authenticated (Meta.Produced tr W n key group main aux) x auth group u) :
    Meta.accumulate tr n (piece tr W n key group main aux (weighted tr.anchor us)) =
      lengthBits us := by
  induction us with
  | nil =>
    change _ = 0
    rw [← silent tr n]
    apply sum_congr tr le
    intro q _ a _
    unfold weighted
    simp only [piece,List.count_nil,Nat.zero_mul,zeros]
  | cons u us ih =>
    rw [weighted_cons,weighed_add tr le,weighed_mul tr le,
      raw_once tr le honest ok (legit u (.head _)),ih (fun w h ↦ legit w (.tail _ h))]
    simp [lengthBits,Nat.add_comm]

end BeeKEMVariants.Dynamic.Delivery.Accounting
