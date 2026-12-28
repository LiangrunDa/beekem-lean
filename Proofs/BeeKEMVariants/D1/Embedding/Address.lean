module

public import Proofs.BeeKEMVariants.D1.Embedding.Inner
public import Proofs.BeeKEMVariants.D1.Machine.TaskBound

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

open Replay.TaskBound

inductive EndPoint (B R : ℕ) where
  | personal (b q : Fin B) (i : Fin R)
  | internal (a : Fin B) (j i : Fin R)

structure Address (B R H : ℕ) where
  path : List (Bool × Bool)
  depth : path.length < H
  side : Bool
  target : EndPoint B R

variable {B : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type} (L : Program B (P z).PK (P z).SK (Bits (bits z)) A)
variable (sel : Select B (MaterialAt P bits z)) (F : Score B (MaterialAt P bits z))
    (R : ℕ) (r : Bool)
variable (G : Goal B A) {H : ℕ}

theorem propagate
    (p : List (Bool × Bool))
    (priv : Protected (tree (primitive S z) L) (hidden (primitive S z) L) sel F)
    (vis : Public (visible (primitive S z) L) sel F) :
    let t := follow (generate S z) (tree (primitive S z) L) R p sel F
    Protected (tree (primitive S z) L) (hidden (primitive S z) L) t.1 t.2 ∧
    Public (visible (primitive S z) L) t.1 t.2 := by
  induction p generalizing sel F with
  | nil => exact ⟨priv,vis⟩
  | cons a l ih =>
    obtain ⟨u,s⟩ := a
    rw [follow]
    exact ih _ _ (Protected.child (generate S z) priv (ordered _ _) R u _)
      (Public.child (generate S z) vis (ordered _ _) R u _)

def task (p : List (Bool × Bool)) :=
  follow (generate S z) (tree (primitive S z) L) R p
    (choose (primitive S z) L G) (score (primitive S z) L G)

theorem usable (p : List (Bool × Bool)) :
    let t := task S z L R G p
    Protected (tree (primitive S z) L) (hidden (primitive S z) L) t.1 t.2 ∧
    Public (visible (primitive S z) L) t.1 t.2 :=
  propagate S z L _ _ R p (protected_slot _ _ _) (public_slot _ _ _)

def test (a : Address B R H) : Input (P z) → ℝ :=
  let t := task S z L R G a.path
  match a.target with
  | .personal b q i => probe S z L (personal S z L t.1 t.2 R a.side b q i)
  | .internal c j i => probe S z L (internal S z L t.1 t.2 R a.side c j i)

end BeeKEMVariants.Dynamic.Embedding
end
