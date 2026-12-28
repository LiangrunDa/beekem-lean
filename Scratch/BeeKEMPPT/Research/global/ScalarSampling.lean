import Scratch.BeeKEMPPT.Research.global.ScalarAdjacent

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_bind_bijective
  uniformOfFintype_bind_bind_fst_equiv uniformOfFintype_prod)

variable {n b c : ℕ} {α β : Type}

def exchange (i : Addresses n) :
    (Bits b × Bits c) × Bundle n b c ≃ Bundle n b c × (Bits b × Bits c) where
  toFun x := (splice i x.1 x.2, x.2.1 i, x.2.2.1 i)
  invFun y := ((y.1.1 i, y.1.2.1 i), splice i y.2 y.1)
  left_inv x := by simp [splice]
  right_inv y := by simp [splice]

theorem reinsert (i : Addresses n) (g : Bundle n b c → PMF β) :
    ((uniformOfFintype (Bits b)).bind fun w =>
      (uniformOfFintype (Bits c)).bind fun t =>
      (uniformOfFintype (Addresses n → Bits b)).bind fun h =>
      (uniformOfFintype (Addresses n → Bits c)).bind fun r =>
      (uniformOfFintype (Tail n b)).bind fun u =>
        g (splice i (w,t) (h,r,u))) =
    (uniformOfFintype (Bundle n b c)).bind g := by
  have e := uniformOfFintype_bind_bind_fst_equiv (exchange i) g
  simpa only [Bundle, ← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map,
    Function.comp_def] using! e

theorem sample [Fintype α] [Nonempty α] (e : Bits n ≃ α) (f : Word → PMF β) :
    (BitString.sampleList n).eval.bind f =
    (uniformOfFintype α).bind (fun x => f (List.ofFn (e.symm x))) := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
  exact uniformOfFintype_bind_bijective e.bijective (by intro t; simp)

variable {σ : Type} {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) (W : Wire R)

def hybrid (z : ℕ) (A : Stage σ) (p : ThinCPA.Out σ) (l : ℕ) : PMF Bool :=
  (uniformOfFintype (RowTape (copies := copies) S z)).bind fun v =>
    (A.guess p.2 (encWord S H W z (mixed S H z p.1 l) v)).eval

variable {S W} {z : ℕ} {C : PPT.Local}

theorem adjacent (ok : EncryptCorrect S W C) (A : ℕ → Stage σ) (p : ThinCPA.Out σ)
    (h₀ : PPT.valid (setup S H) z p.1.msg₀ = true) (h₁ : PPT.valid (setup S H) z p.1.msg₁ = true)
    (i : Addresses (copies z)) (dir : Bool) :
    (drawCipher S C z (part (bits z) (index i) (p.1.select dir)) >>=
      finish S copies C A z (index i,p)).eval =
    hybrid S H W z (A z) p (step (index i) dir) := by
  simp only [drawCipher, finish, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  apply Eq.trans _ (reinsert i (fun v =>
    ((A z).guess p.2 (encWord S H W z (mixed S H z p.1 (step (index i) dir)) v)).eval))
  rw [sample (Equiv.refl (Bits (bits z)))]
  congr 1
  funext k
  rw [sample (Equiv.refl (Bits (S.coins z).length))]
  congr 1
  funext t
  rw [sample (tapes (copies z) (bits z))]
  congr 1
  funext h
  rw [sample (tapes (copies z) (S.coins z).length)]
  congr 1
  funext r
  rw [sample (vector (copies z) (bits z))]
  congr 1
  funext u
  exact congrArg (fun ct => ((A z).guess p.2 ct).eval)
    (response_correct H ok p.1 h₀ h₁ i dir (k,t) (h,r,u))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice
