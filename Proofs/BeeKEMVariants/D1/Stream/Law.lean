module

public import Proofs.BeeKEMVariants.D1.Stream.Run

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire.Entropy Finset
open scoped BigOperators

variable {b n : ℕ} (d : Client M Word Word Word A) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits b) (C : Local) (z : ℕ)

def draw (n : ℕ) (q : Fin Q) (y : Frame Q M A) (f : Frame Q M A → ℝ) : ℝ :=
  match decided d y with
  | none => f (advance d k w clock q y (silent b))
  | some a =>
    let h := y.pub.idx.state.hist
    𝔼 v : Bits (width (dirty h a) a.row.isSome n b),
      f (advance d k w clock q y (sample C z h (old y.pub a.author) a n b v).value)

theorem draw_eq (q : Fin Q) (y : Frame Q M A) (ok : Shaped d y) (f : Frame Q M A → ℝ) :
    (𝔼 a : Block M n b, f (one d k w clock C z q y a)) = draw d k w clock C z n q y f := by
  unfold one post draw
  cases pub : decided d y with
  | none => simp only [Fintype.expect_const]
  | some a =>
    exact sample_mean C z y.pub.idx.state.hist (old y.pub a.author) a n (ok a pub)
      (fun v ↦ f (advance d k w clock q y v.value))

def distribution (x : Fin M) (n : ℕ) (i : ℕ) (f : Frame Q M A → ℝ) :=
  Sampling.integrate (beginAt d Q x) (draw d k w clock C z n) i f

variable {d} (p : Inputs S W m t r)
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}

theorem law (sim : Simulates S W z c d) (x : Fin M) (clock : Fin Q → Bits (bits z))
    (i : ℕ) (le : i ≤ Q) (f : Frame Q M A → ℝ) :
    (𝔼 X : Embedding.Draws S z (Q*(M+1)),
      f (feed d x k w clock p.program z (blocks S z Q M X) i)) =
      distribution d k w clock p.program z x (S.pairs z).length i f := by
  have split := blocks_mean S z Q M (fun v ↦ f (feed d x k w clock p.program z v i))
  refine split.trans ?_
  refine Eq.trans ?_ (Sampling.law (beginAt d Q x) (one d k w clock p.program z)
    (draw d k w clock p.program z (S.pairs z).length)
    (fun j u φ ↦ draw_eq _ _ _ _ _ _ _ _ (shaped p sim x k w clock j u) φ) i le f)
  congr 2

theorem transcripts (sim : Simulates S W z c d) (x : Fin M) (clock : Fin Q → Bits (bits z))
    (f : Transcript (Fin M) → ℝ) :
    (𝔼 X : Embedding.Draws S z (Q*(M+1)),
      f ((Play.external p z x X).run (Play.player c Q) k w clock)) =
      distribution d k w clock p.program z x (S.pairs z).length Q (f ∘ result d) := by
  simp_rw [output p sim]
  exact law k w z p sim x clock Q le_rfl (f ∘ result d)

end BeeKEMVariants.Dynamic.Stream
end
