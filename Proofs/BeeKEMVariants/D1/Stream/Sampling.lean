module

public import Proofs.BeeKEMVariants.D1.Stream.Frame
public import Proofs.BeeKEM.PPT.Scalar.Replay

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open Finset
open scoped BigOperators
namespace Sampling

variable {X Y : Type} (init : Y) (step : Fin Q → Y → X → Y)

def run (x : Fin Q → X) : ℕ → Y
  | 0 => init
  | i+1 =>
    let prev := run x i
    if h : i < Q then step ⟨i,h⟩ prev (x ⟨i,h⟩) else prev

theorem next (x : Fin Q → X) (j : Fin Q) :
    run init step x (j.val+1) = step j (run init step x j.val) (x j) := by
  rw [run,dite_eq_left j.isLt]

theorem prior (x : Fin Q → X) (j : Fin Q) (a : X) (i : ℕ) (le : i ≤ j.val) :
    run init step (Function.update x j a) i = run init step x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let k : Fin Q := ⟨i,(Nat.le_of_succ_le le).trans_lt j.isLt⟩
    have lt : k < j := le
    rw [next init step _ k,next init step _ k,Function.update_of_ne lt.ne,ih (Nat.le_of_succ_le le)]

def integrate (draw : Fin Q → Y → (Y → ℝ) → ℝ) : ℕ → (Y → ℝ) → ℝ
  | 0, f => f init
  | i+1, f =>
    if h : i < Q then integrate draw i (fun y ↦ draw ⟨i,h⟩ y f)
    else integrate draw i f

variable [Fintype X] [Nonempty X]

theorem law (draw : Fin Q → Y → (Y → ℝ) → ℝ)
    (one : ∀ (j : Fin Q) (x : Fin Q → X) (f : Y → ℝ),
      let y := run init step x j.val
      (𝔼 a : X, f (step j y a)) = draw j y f)
    (i : ℕ) (le : i ≤ Q) (f : Y → ℝ) :
    (𝔼 x, f (run init step x i)) = integrate init draw i f := by
  induction i generalizing f with
  | zero => simp only [run,integrate,Fintype.expect_const]
  | succ i ih =>
    let j : Fin Q := ⟨i,le⟩
    rw [integrate,dite_eq_left (show i < Q from le),← ih (Nat.le_of_succ_le le)]
    refine (ScalarTransfer.Record.Original.redraw
      (fun x : Fin Q → X ↦ x j) (fun x v ↦ Function.update x j v)
      (fun _ _ ↦ Function.update_self ..) (fun _ ↦ Function.update_eq_self ..)
      (fun _ _ _ ↦ Function.update_idem ..) (fun x ↦ f (run init step x (i+1)))).trans ?_
    refine expect_congr rfl fun x _ ↦ ?_
    refine Eq.trans ?_ (one j x f)
    refine expect_congr rfl fun a _ ↦ ?_
    rw [next init step _ j,prior init step x j a _ le_rfl,Function.update_self]

end Sampling

end BeeKEMVariants.Dynamic.Stream
end
