module

public import Proofs.BeeKEMVariants.D1.Embedding.Oracle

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
    (R : ℕ) (r : Bool) (b q : Fin B) (i : ℕ)

def personal : LocalTest B P bits z Unit where
  q := q
  side := r
  locate _ _ := b
  finish s _ x y :=
    directTest (generate S z) (tree (primitive S z) L) sel F R r i s b q (plain x) y

theorem personal_hide (ok : Protected (tree (primitive S z) L)
    (hidden (primitive S z) L) sel F) :
    hide S z (personal S z L sel F R r b q i) := by
  intro s w x k y
  dsimp only [personal]
  by_cases h : L.role q = .member
  · rw [fake_eq]
    exact Protected.direct_eq (generate S z) R r i s ok (ordered _ _)
      (fill_member (primitive S z) L q _ _ h) y
  have no (d : Env B (MaterialAt P bits z)) :
      ¬keyed (tree (primitive S z) L) sel r b q d :=
    fun use ↦ h (pointer_leaf ((keyed_iff _).mp use).1).1
  simp [directTest,no]

theorem personal_patch (ok : Public (visible (primitive S z) L) sel F) :
    patch S z L (personal S z L sel F R r b q i) := by
  intro real w x y t u
  dsimp only [personal,directTest]
  split
  · rename_i pos
    have eq := ((keyed_iff _).mp pos).1
    apply Public.patch (generate S z) ok
    apply marked S z L y b r real (x q).pair.1 t u
    intro a addr
    rw [eq] at addr
    rcases addr with addr | addr
    · obtain rfl := Child.leaf.inj addr
      rfl
    contradiction
  rfl

theorem personal_signed
    (priv : Protected (tree (primitive S z) L) (hidden (primitive S z) L) sel F)
    (vis : Public (visible (primitive S z) L) sel F) :
    let D := personal S z L sel F R r b q i
    let f := Edge.test S z (context S z L D)
    (𝔼 w : Draws S z B, directSlot (generate S z) (tree (primitive S z) L)
      sel F R r b q (plain (draw S z w)) i) = rate S z true f - rate S z false f := by
  dsimp only
  rw [← single_input S z L _ (personal_hide S z L sel F R r b q i priv)
    (personal_patch S z L sel F R r b q i vis)]
  simp only [accept,personal,Fintype.expect_const,directSlot,expect_sub_distrib]
  rfl

end BeeKEMVariants.Dynamic.Embedding
end
