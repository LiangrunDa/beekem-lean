module

public import Proofs.BeeKEMVariants.D1.Embedding.Hybrid

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

open Vault Replay.TaskBound
variable {B Q : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A Ω : Type} [Fintype Ω]
  (D : Ω → Actor B (P z).PK (P z).SK (Bits (bits z)) A)
  (slots : Fin Q ↪ Fin B) (R : ℕ)
variable (M : ℕ)

abbrev Outer (Ω : Type) (B bits : ℕ) := Ω × Coins B (Bits bits)

def clients (j : Fin Q) (s : Bool) (v : Outer Ω B (bits z)) :=
  driver (D v.1) (offset (slots j) s) v.2

def aims (j : Fin Q) (v : Outer Ω B (bits z)) :=
  Vault.target (D v.1) (slots j)

def Checks : Prop :=
  ∀ j s v (x : Draws S z B) b,
    let L := clients z D slots j s v
    let G := aims z D slots j v
    let d := plain (draw S z x)
    Controller.choose (primitive S z) L G d = some b →
    Session (tree (primitive S z) L) M d b

def addressTest (j : Fin Q) (s : Bool) (a : Address B R (Nat.clog 2 M + 1)) :=
  reader S z (clients z D slots j s) R (aims z D slots j) a

def Close (η : ℝ) : Prop :=
  ∀ j s, AllSmall S z (clients z D slots j s) R (aims z D slots j) (Nat.clog 2 M+1) η

variable {η : ℝ}

theorem part_estimate (checks : Checks S z D slots M)
    (small : Close S z D slots R M η) (j : Fin Q) (s : Bool) :
    |𝔼 w, part S z D slots R j s w| ≤
      ((B:ℝ) / ((R:ℝ)+1)) * tasks (Nat.clog 2 M + 1) +
      (loss B R (Nat.clog 2 M+1) : ℝ) * η := by
  have h := single_bound S z (clients z D slots j s) R (aims z D slots j)
    (M := M) (checks j s) (small j s)
  rw [uniform_product] at h
  exact h

theorem finite_bound (pos : 0 < R) (elig : Eligible S z D slots)
    (checks : Checks S z D slots M) (small : Close S z D slots R M η) :
    |delta S z D| ≤
      (2 * Q * B * tasks (Nat.clog 2 M+1) : ℕ) / ((R:ℝ)+1) +
      (2 * Q * loss B R (Nat.clog 2 M+1) : ℕ) * η := by
  rw [total S z D slots R pos elig]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum fun j _ ↦
    (abs_sub ..).trans (add_le_add (part_estimate S z D slots R M checks small j true)
      (part_estimate S z D slots R M checks small j false))).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end BeeKEMVariants.Dynamic.Embedding
end
