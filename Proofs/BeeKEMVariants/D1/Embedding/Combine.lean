module

public import Proofs.BeeKEMVariants.D1.Embedding.Address

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

open Replay.TaskBound
variable {B : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A Ω : Type} [Fintype Ω] (L : Ω → Program B (P z).PK (P z).SK (Bits (bits z)) A)
    (R : ℕ) (G : Ω → Goal B A) {H : ℕ}

def reader (a : Address B R H) (v : Input (P z)) :=
  𝔼 w, test S z (L w) R (G w) a v

theorem rate_reader (a : Address B R H) (m : Bool) :
    rate S z m (reader S z L R G a) =
      𝔼 w, rate S z m (test S z (L w) R (G w) a) := by
  unfold rate reader
  symm
  rw [expect_comm]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [expect_comm]
  exact expect_congr rfl fun _ _ ↦ expect_comm _ _ _

def AllSmall (h : ℕ) (η : ℝ) : Prop :=
  ∀ a : Address B R h,
    |rate S z true (reader S z L R G a) - rate S z false (reader S z L R G a)| ≤ η

theorem coverage {η : ℝ} (small : AllSmall S z L R G H η) :
    Covers (generate S z) (fun w ↦ tree (primitive S z) (L w))
      (fun w ↦ choose (primitive S z) (L w) (G w))
      (fun w ↦ score (primitive S z) (L w) (G w)) R η H := by
  intro p hp
  have ok (w : Ω) := usable S z (L w) R (G w) p
  constructor
  · intro w r
    exact Public.quiet _ (ok w).2 r (fun b d h x ↦ irrelevant _ _ d b x r h) R
  · intro r b q i hi
    have bound := small ⟨p,hp,r,.personal b q ⟨i,hi⟩⟩
    rw [rate_reader,rate_reader,← expect_sub_distrib] at bound
    refine le_trans (le_of_eq (congrArg abs ?_)) bound
    refine expect_congr rfl fun w _ ↦ ?_
    exact personal_signed S z (L w) _ _ R r b q i (ok w).1 (ok w).2
  · intro r a j i hj hi
    have bound := small ⟨p,hp,r,.internal a ⟨j,hj⟩ ⟨i,hi⟩⟩
    rw [rate_reader,rate_reader,← expect_sub_distrib] at bound
    refine le_trans (le_of_eq (congrArg abs ?_)) bound
    refine expect_congr rfl fun w _ ↦ ?_
    exact internal_signed S z (L w) _ _ R r a j i (ok w).2

theorem single_bound {M : ℕ} {η : ℝ}
    (ok : ∀ w (x : Draws S z B) j,
      choose (primitive S z) (L w) (G w) (plain (draw S z x)) = some j →
      Session (tree (primitive S z) (L w)) M (plain (draw S z x)) j)
    (small : AllSmall S z L R G (Nat.clog 2 M + 1) η) :
    |𝔼 w, gap (read (generate S z) (choose (primitive S z) (L w) (G w)))
      (pay (generate S z) (score (primitive S z) (L w) (G w))) R| ≤
      ((B:ℝ) / ((R:ℝ)+1)) * tasks (Nat.clog 2 M + 1) +
      (loss B R (Nat.clog 2 M+1) : ℝ) * η :=
  (coverage S z L R G small).heap_le ok
    (fun _ ↦ pull_covered _ _ (Controller.bounded _ _ _))

end BeeKEMVariants.Dynamic.Embedding
end
