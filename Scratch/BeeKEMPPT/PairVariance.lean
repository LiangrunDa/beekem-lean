import Scratch.BeeKEMPPT.Research.moments.TrialPairClose
import Scratch.BeeKEMPPT.Research.matrix.PublicSmall
import Scratch.BeeKEMPPT.Research.global.CipherSmall

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window Levels.Family
open scoped NNReal ENNReal BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

section Finite

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

omit [Fintype X] [Nonempty X] [Nonempty Y] in

theorem replay_difference (f : X → Y → ℝ) (p r : X) :
    (𝔼 d, 𝔼 t, (f p d - f r d) * (f p t - f r t)) =
      ((𝔼 t, f p t) - (𝔼 t, f r t))^2 := by
  rw [← expect_sub_distrib, pow_two]
  simp only [← mul_expect, ← expect_mul]

theorem two_copies (f : X → ℝ) :
    (𝔼 p, 𝔼 r, (f p - f r)^2) = 2 * ((𝔼 p, (f p)^2) - (𝔼 p, f p)^2) := by
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    ← mul_expect,← expect_mul]
  ring

end Finite

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

def spread : ℝ :=
  (𝔼 p, 𝔼 r, 𝔼 d, 𝔼 t, (g.signed p d - g.signed r d) * (g.signed p t - g.signed r t)) / 2

theorem spread_eq :
    g.spread = g.pressure - (𝔼 p, 𝔼 t, g.signed p t)^2 := by
  unfold spread pressure
  simp only [replay_difference]
  rw [two_copies (fun p => 𝔼 t, g.signed p t)]
  ring

theorem spread_nonneg : 0 ≤ g.spread := by
  rw [spread_eq]
  exact sub_nonneg.mpr (mean_sq _)

theorem mean_balance :
    (remainder g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k)^2 =
      g.publicTotal + (g.privateTotal - g.spread) + g.cipherTotal := by
  rw [g.spread_eq, g.pressure_support, g.mean_eq]
  ring

end Run

section Original

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem program_spread (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Fields.Machine.tagged a (channel S W m) W q r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      (Upper q (fun z k ↦ let g := original S W m q r A z k; g.privateTotal - g.spread) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,fast,ok,close⟩ := residual_program p hk err hh room a
  refine ⟨A,fast,ok,?_⟩
  intro priv
  have cipher := Cipher.total_small p se fast
  have pub := Public.public_small p hk fast
  obtain ⟨ε,small,bound⟩ := Upper.add (Upper.add pub priv) cipher
  apply close (fun _ _ _ _ _ _ => 1) (fun _ => 1) (.const 1) (fun _ _ _ _ _ _ => by norm_num)
  refine ⟨fun z => NNReal.sqrt (ε z),small.sqrt,?_⟩
  intro z k pos up
  let g := original S W m q r A z k
  rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe]
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs]
  exact g.mean_balance.le.trans (bound z k pos up)

end Original

#print axioms replay_difference
#print axioms two_copies
#print axioms Run.spread_eq
#print axioms Run.spread_nonneg
#print axioms Run.mean_balance
#print axioms Public.public_small
#print axioms Cipher.total_small
#print axioms program_spread

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
