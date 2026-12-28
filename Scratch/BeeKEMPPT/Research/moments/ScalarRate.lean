module

public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Scratch.BeeKEMPPT.Research.fresh_joint.Rectangle

@[expose] public section
noncomputable section

namespace JointRows.Bee.ScalarBridge

open Cslib Cslib.Probability Turing.MultiTapeTM Finset
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open ScalarTransfer.Product
open scoped BigOperators

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r) (Z : Scalar.Test → Bool) (u : ℕ → ℕ)

def reader : Reader := fun x ↦ do
  let ω ← BitString.sampleList (u x.1.1)
  let v := x.1.2
  return Z (x.1.1, ω, left (left (right v)), right (left (right v)), left v,
    left x.2, right (right v), right x.2)

theorem fast (hZ : Scalar.Time Z) (hu : ComputableInPolyTime u encUnary encUnary) :
    Fast (reader Z u) := by
  unfold Scalar.Time Scalar.code at hZ
  unfold Fast
  realize_ppt [reader]

private theorem bit (x : Bool) : (PMF.pure x true).toReal = if x then 1 else 0 := by
  cases x <;> simp [PMF.pure_apply]

private theorem response (z : ℕ) (a : Rect.Seed S z) (x : Rect.Branch S z)
    (y : Rect.Seed S z) (k : Rect.Tape (bits z)) (b : Bool) :
    Rect.response p true (reader Z u) z a x y
        (if b then Rect.share p z x.2.1 y else List.ofFn k) =
      𝔼 ω : Rect.Tape (u z),
        let g := fun t ↦ ((S.pairs z).run t).value
        let c := (P z).enc ((P z).share (g a).1 (g x.1).2) (g x.2.1).2
          ((S.coins z).run x.2.2).value
        let t := if b then (P z).share (g y).1 (g x.2.1).2 else (S.key z).symm k
        Scalar.observe S w Z z (List.ofFn ω) (g a) (g x.1).1 (g x.2.1).1 (g y).1 c t := by
  simp only [Rect.response, Rect.prob, reader, Rect.info, Rect.view, full, ite_true,
    left_pair, right_pair, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    Rect.eval_tape, bit]
  rw [Rect.shared p z x.1 a, Rect.shared p z x.2.1 y]
  cases b <;> simp only [Rect.share, Rect.key, p.good.keys z, p.good.share z, p.good.encrypt z,
    Scalar.observe, Fields.pairCode, Setup.enc, Bool.false_eq_true, ↓reduceIte,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem rotate {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] (f : A → B → C → D → E → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, 𝔼 e, f a b c d e) =
    (𝔼 e, 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f a b c d e) := by
  refine Eq.trans (expect_congr rfl fun a _ ↦ ?_) (expect_comm _ _ _)
  refine Eq.trans (expect_congr rfl fun b _ ↦ ?_) (expect_comm _ _ _)
  refine Eq.trans (expect_congr rfl fun c _ ↦ ?_) (expect_comm _ _ _)
  exact expect_comm _ _ _

theorem signed (z : ℕ) :
    (rate (rows p) full (labels p) (reader Z u) true z true).toReal -
      (rate (rows p) full (labels p) (reader Z u) false z true).toReal =
      Scalar.mean S w Z u z := by
  rw [show full = Rect.view true from rfl, Rect.rate_eq, Rect.rate_eq]
  simp only [↓response, ← expect_sub_distrib, Bool.false_eq_true, ↓reduceIte]
  rw [rotate]
  simp only [Rect.expect_pair, Scalar.mean, Scalar.raw, ScalarTransfer.Record.oneMean]
  refine expect_congr rfl fun ω _ ↦ expect_congr rfl fun a _ ↦
    expect_congr rfl fun f _ ↦ expect_congr rfl fun m _ ↦ ?_
  rw [expect_comm]
  simp only [ScalarTransfer.Record.trial, expect_sub_distrib, Fintype.expect_const]

theorem exists_reader (hZ : Scalar.Time Z) (hu : ComputableInPolyTime u encUnary encUnary) :
    ∃ d : Reader, Fast d ∧ ∀ z,
      (rate (rows p) full (labels p) d true z true).toReal -
        (rate (rows p) full (labels p) d false z true).toReal = Scalar.mean S w Z u z :=
  ⟨reader Z u, fast Z u hZ hu, signed p Z u⟩

#print axioms reader
#print axioms fast
#print axioms bit
#print axioms response
#print axioms rotate
#print axioms signed
#print axioms exists_reader

end JointRows.Bee.ScalarBridge
end
