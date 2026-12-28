module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialRows

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

variable {B : ℕ} {idx : Index M} {xs : List (Report M)} {key : Name (Fin M)}

def device (B : ℕ) (xs : List (Report M)) := Device.stream B (rows xs)

def settled (B : ℕ) (z : Device) (s : View) (g : ℕ) :=
  decide (z.t.debt s g = 0 ∧
    ∀ w ∈ Codes.words B z.c (z.t.slow g),
      Codes.mask B z.c (z.t.slow g) w ⊆ Codes.mask B z.c (z.t.bank.later ∩ s) w)

theorem settled_iff {z : Device} (ok : z.Good B) (s : View) (g : ℕ) :
    settled B z s g = true ↔ z.t.span g ⊆ s := by
  rw [settled,decide_eq_true_eq]
  change z.t.debt s g = 0 ∧ Codes.test B z.c z.t s g ↔ _
  rw [Codes.test_iff ok.1 ok.2,Table.span,Finset.union_subset_iff,
    Table.debt,Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset]

theorem checked (wide : 0 < B) (valid : ∀ p ∈ xs, Accurate idx p)
    (found : key ∈ keys xs) (seen : Finset (Name (Fin M))) :
    settled B (device B xs) (seen.image number) (number key) = true ↔ idx key ⊆ seen := by
  obtain ⟨ok,_,span⟩ := Device.scan wide (rows xs)
  have same : (device B xs).t.span (number key) = (idx key).image number :=
    Finset.ext fun i ↦ (span _ _).trans (installed valid found i)
  change Device.Good B (device B xs) at ok
  rw [settled_iff ok,same,Finset.image_subset_image_iff injective]

def press (B : ℕ) (z : Device) (seen : Finset (Name (Fin M))) (y : Fin M) (k : ℕ) :=
  settled B z (seen.image number) (number (y,k))

theorem verified (wide : 0 < B) (valid : ∀ p ∈ xs, Accurate (dictionary tr n) p)
    (found : key ∈ keys xs) (seen : Finset (Name (Fin M))) :
    press B (device B xs) seen key.1 key.2 =
      HotWire.balance (HotWire.archive tr n) seen key.1 key.2 := by
  rw [Bool.eq_iff_iff,press,HotWire.balance,decide_eq_true_eq,Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset]
  exact checked wide valid found seen

theorem append (B : ℕ) (xs ys : List (Report M)) :
    device B (xs ++ ys) = (rows ys).foldl (Device.insertOne B) (device B xs) := by
  rw [device,append_rows,Device.stream,List.foldl_append]
  rfl
theorem indexed (wide : 0 < B) (valid : ∀ p ∈ xs, Accurate (dictionary tr n) p)
    {p : Report M} (found : p ∈ xs) (seen : Finset (Name (Fin M)))
    (cached : Ptr (Fin M) → Option Bool) :
    HotWire.indexed p.1 (D1Paid.done seen) (press B (device B xs) seen) cached =
      HotWire.indexed p.1 (D1Paid.done seen)
        (HotWire.balance (HotWire.archive tr n) seen) cached := by
  apply List.map_congr_left
  intro ref mem
  cases ref with
  | inl _ => rfl
  | inr k =>
    have eq := verified tr wide valid (key_of found mem) seen
    simp only [Sum.elim_inr,eq]

def blocks (B : ℕ) (z : Device) (g : ℕ) :=
  (Codes.words B z.c (z.t.slow g)).card

def charge (B : ℕ) (z : Device) (h : Header (Fin M)) :=
  ((h.refs.filterMap Sum.getRight?).map fun j ↦
    1 + 2 * blocks B z (number (h.name.1,j))).sum
theorem charge_bound (wide : 0 < B) (xs : List (Report M)) (b : Fin Q) (e : Event (Fin M)) :
    let z := device B xs
    charge B z (Meta.causal tr b e) ≤ 1 + 2 * (2 * z.t.bank.cap - 1) := by
  intro z
  let rs := (HotWire.refs tr b e).filterMap Sum.getRight?
  have le : rs.length ≤ 1 := HotWire.one_aux tr b e
  change (rs.map fun j ↦ 1 + 2 * blocks B z (number ((Meta.causal tr b e).name.1,j))).sum ≤ _
  cases eq : rs with
  | nil => exact Nat.zero_le _
  | cons k ks =>
    rw [eq,List.length_cons] at le
    have len : ks = [] := List.length_eq_zero_iff.mp (by omega)
    rw [len,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (((Device.work wide (rows xs)).2.1 _).trans (min_le_right ..))) 1
end Proofs.BeeKEM.Variants.C1.Material
