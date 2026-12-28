module

public import Proofs.BeeKEMVariants.D1.Embedding.Leaf

@[expose] public section

-- The experiment uses products of several finite tables of random bits.
set_option synthInstance.maxSize 1024

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {B : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type} (L : Program B (P z).PK (P z).SK (Bits (bits z)) A)
variable (sel : Select B (MaterialAt P bits z)) (F : Score B (MaterialAt P bits z))
    (R : ℕ) (r : Bool) (a : Fin B) (j i : ℕ)

def internal : LocalTest B P bits z (Draws S z B) where
  q := a
  side := r
  locate w x := (sel (start (plain (draw S z w)) a 2 x)).getD a
  finish s w x y :=
    insideTest (generate S z) (tree (primitive S z) L) sel F R r i s a j (plain (draw S z w)) x y

theorem internal_hide (ok : Public (visible (primitive S z) L) sel F) :
    hide S z (internal S z L sel F R r a j i) := by
  intro s w x k y
  dsimp only [internal]
  by_cases h : L.role a = .parent
  · rw [fake_eq]
    exact Public.anchor (generate S z) ok (ordered _ _)
      (anchor (primitive S z) L _ a _ _ h) R r i j s y
  have no : down (tree (primitive S z) L) sel r (plain (draw S z w)) ≠ some a := by
    intro yes
    obtain ⟨_,_,bad⟩ := down_parent yes
    exact h (pointer_fork bad).1
  simp only [insideTest,no,↓reduceIte]

theorem internal_patch (ok : Public (visible (primitive S z) L) sel F) :
    patch S z L (internal S z L sel F R r a j i) := by
  intro real w x y t u
  dsimp only [internal]
  apply Public.terminal (generate S z) ok
  intro b hit child
  rw [hit, Option.getD_some]
  apply marked S z L y b r real (x a).pair.1 t u
  intro v role
  rw [child] at role
  rcases role with eq | eq
  · contradiction
  obtain rfl := Child.fork.inj eq
  rw [newest]

def probe {Ω : Type} [Fintype Ω] (D : LocalTest B P bits z Ω) :=
  Edge.test S z (context S z L D)

theorem internal_signed (vis : Public (visible (primitive S z) L) sel F) :
    let D := internal S z L sel F R r a j i
    let f := probe S z L D
    (𝔼 w : Draws S z B, insideSlot (generate S z) (tree (primitive S z) L)
      sel F R r a (plain (draw S z w)) j i) = rate S z true f - rate S z false f := by
  dsimp only [probe]
  rw [← single_input S z L _ (internal_hide S z L sel F R r a j i vis)
    (internal_patch S z L sel F R r a j i vis)]
  simp only [accept,internal,insideSlot,expect_sub_distrib]
  rfl

end BeeKEMVariants.Dynamic.Embedding
end
