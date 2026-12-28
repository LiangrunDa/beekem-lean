import Scratch.BeeKEMPPT.Research.fresh_machine.LoopCore

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

namespace Code
variable (B : Code X)

def liveCap (x : X) :=
  2 * B.space x + 2 * Inspect.logBudget (B.m x) (B.q x) + 10

def reqCap (x : X) := 8 * B.m x + 2 * B.q x + 30

structure Budget (enc : X ↪ Word) (bound : ℕ → ℕ) where
  limit : ℕ → ℕ
  c : ℕ
  d : ℕ
  start : ∀ x, (B.boot x).length ≤ limit (enc x).length
  call : ∀ x (host req : Word), host.length ≤ B.liveCap x → req.length ≤ B.reqCap x →
    let out := B.system.call ((x,host),req)
    out.1.length ≤ limit (enc x).length ∧ out.2.length ≤ limit (enc x).length
  frame : ∀ x, let U := limit (enc x).length
    2 * (B.liveCap x + U) + 1 + bound U ≤ PPT.Frontier.capacity enc c d x

variable {B} {bound : ℕ → ℕ}

theorem Time.liveCap (hB : B.Time enc) : ComputableInPolyTime B.liveCap enc encUnary :=
  unary_add' (unary_add' (unary_mul' (.const 2) hB.space)
      (unary_mul' (.const 2) (Inspect.logBudget_time hB.m hB.q))) (.const 10)

theorem Time.reqCap (hB : B.Time enc) : ComputableInPolyTime B.reqCap enc encUnary :=
  unary_add' (unary_add' (unary_mul' (.const 8) hB.m)
      (unary_mul' (.const 2) hB.q)) (.const 30)

theorem Time.budget (hB : B.Time enc) (hp : PolynomiallyBounded bound) :
    Nonempty (B.Budget enc bound) := by
  obtain ⟨a,b,boot⟩ := hB.boot.polyBounded_length.exists_le
  obtain ⟨e,f,call⟩ := hB.system.call.polyBounded_length.exists_le
  obtain ⟨l,j,live⟩ := hB.liveCap.polyBounded_length.exists_le
  obtain ⟨u,v,short⟩ := hB.reqCap.polyBounded_length.exists_le
  simp only [TreeStack.size_unary, encBits_apply] at boot live short
  let H := fun n : ℕ ↦ l * (n+1)^j
  let R := fun n : ℕ ↦ u * (n+1)^v
  let L := fun n : ℕ ↦ a * (n+1)^b + e * (4*n + 2*H n + R n + 4)^f
  have pH : PolynomiallyBounded H := by unfold H; fun_prop
  have pR : PolynomiallyBounded R := by unfold R; fun_prop
  have pL : PolynomiallyBounded L := by unfold L; fun_prop
  have total : PolynomiallyBounded (fun n ↦ 2 * (H n + L n) + 1 + bound (L n)) :=
    (((PolynomiallyBounded.const 2).mul (pH.add pL)).add (.const 1)).add (hp.comp pL)
  obtain ⟨c,d,room⟩ := polynomiallyBounded_iff_le.mp total
  refine ⟨L,c,d,fun x ↦ (boot x).trans (Nat.le_add_right _ _), ?_,?_⟩
  · intro x host req len size
    have h := call ((x,host),req)
    simp only [length_encProd, encBits_apply] at h
    have lh : host.length ≤ H (enc x).length := len.trans (live x)
    have lr : req.length ≤ R (enc x).length := size.trans (short x)
    have k : 2*(B.system.call ((x,host),req)).1.length + 1 +
        (B.system.call ((x,host),req)).2.length ≤ L (enc x).length := by
      refine h.trans (le_trans ?_ (Nat.le_add_left _ _))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    dsimp only
    omega
  intro x
  refine le_trans ?_ (room (enc x).length)
  have hx : B.liveCap x ≤ H (enc x).length := live x
  omega

def run (J : B.Budget enc bound) (a : Driver) :=
  B.system.run (wrapped a) enc J.c J.d

theorem Time.run (hB : B.Time enc) {a : Driver} (ha : a.Time) (J : B.Budget enc bound) :
    ComputableInPolyTime (Code.run J a) enc encBits :=
  hB.system.run (wrapped_time ha) _ _

end Code

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop
