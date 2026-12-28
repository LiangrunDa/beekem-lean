import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairKey

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

theorem prepared_off {o o' : g.Old} {f f' : g.Focus} (t : g.CoinTable)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) (a b : (P g.z).PK)
    (ho : ∀ w, w ≠ v → o w = o' w) (hf : ∀ l, l ≠ j → f l = f' l) :
    g.prepared o f t j v a b = g.prepared o' f' t j v a b := by
  unfold prepared
  congr 1
  · funext w
    by_cases h : w = v
    · simp [h]
    simp [h,ho w h]
  · funext l
    by_cases h : l = j
    · simp [h]
    simp [h,hf l h]

theorem redraw (p : g.Fixed) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    (𝔼 o, 𝔼 f, 𝔼 t, 𝔼 u, 𝔼 k, g.ordered p o f t u j v (o v) (f j) k) =
      𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k, g.ordered p o f t u j v a b k := by
  let F (o : g.Old) (a : g.PairSeed) (f : g.Focus) (b : g.PairSeed) :=
    𝔼 t, 𝔼 u, 𝔼 k, g.ordered p o f t u j v a b k
  calc
    _ = 𝔼 o, 𝔼 a, 𝔼 f, F o a f (f j) := by
      refine fresh_slot v (fun o a => 𝔼 f, F o a f (f j)) ?_
      intro o o' ho a
      refine expect_congr rfl fun f _ => expect_congr rfl fun t _ =>
        expect_congr rfl fun u _ => expect_congr rfl fun k _ => ?_
      simp only [ordered,observation,g.prepared_off t j v _ _ ho (f := f) (f' := f) (fun _ _ => rfl)]
    _ = _ := by
      refine expect_congr rfl fun o _ => expect_congr rfl fun a _ => fresh_slot j (F o a) ?_
      intro f f' hf b
      refine expect_congr rfl fun t _ => expect_congr rfl fun u _ => expect_congr rfl fun k _ => ?_
      simp only [ordered,observation,g.prepared_off t j v _ _ (o := o) (o' := o) (fun _ _ => rfl) hf]
theorem ordered_mean (p : g.Fixed) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    (𝔼 t, 𝔼 u, g.keyChange p t u (j.val * g.N g.z + v.val)) =
      𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k, g.ordered p o f t u j v a b k := by
  rw [← g.redraw p j v]
  simp_rw [g.fresh_candidate p _ j v]
  rw [g.unpack_mean]
  refine expect_congr rfl fun o _ => expect_congr rfl fun f _ => expect_congr rfl fun t _ => ?_
  refine Fintype.expect_equiv g.curry _ _ fun u => expect_congr rfl fun k _ => ?_
  simp only [ordered,observation,prepared_mask,readAt,shared,source,Record.Machine.source,
    Record.seed,unpack,Equiv.apply_symm_apply]
  rfl

theorem key_test (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    g.test g.keyChange (j.val*g.N g.z + v.val) =
      𝔼 p, 𝔼 d, 𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
        g.signed p d * g.ordered p o f t u j v a b k := by
  refine expect_congr rfl fun p _ => expect_congr rfl fun d _ => ?_
  simp only [← mul_expect]
  rw [g.ordered_mean]

theorem by_cells {D N : ℕ} (score : ℕ → ℝ) :
    (∑ n ∈ range (D*N), score n) = ∑ j : Fin D, ∑ v : Fin N, score (j.val*N+v.val) := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (finProdFinEquiv (m := D) (n := N)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => congrArg score ?_
  change v.val + N*j.val = j.val*N+v.val
  ac_rfl

def keySide (p : g.Fixed) (o : g.Old) (f : g.Focus) (t : g.CoinTable)
    (u : g.Fresh) (a b : (P g.z).PK) (r : (P g.z).SK) (k : (P g.z).DK) : ℝ :=
  ∑ j, ∑ v, g.observation p o f t u j v a b r k

def keyTotal : ℝ :=
  𝔼 p, 𝔼 d, 𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
    let H := g.keySide p o f t u (g.pairAt a).1 (g.pairAt b).1 (g.secret a)
    g.signed p d * (H ((P g.z).share (g.pairAt a).1 (g.secret b)) - H (g.randomKey k))

def cipherTotal : ℝ :=
  𝔼 p, 𝔼 d, g.signed p d *
    (∑ j, ∑ v, (g.externalGap p p.1 j v - g.externalGap p p.2.2.1 j v))

theorem move_pair {I J X : Type} [Fintype I] [Fintype J] [Fintype X] (F : I → J → X → ℝ) :
    (∑ i, ∑ j, 𝔼 x, F i j x) = 𝔼 x, ∑ i, ∑ j, F i j x := by
  rw [expect_sum_comm]
  exact sum_congr rfl fun _ _ => (expect_sum_comm _ _ _).symm

theorem pressure_coupled : g.pressure = g.keyTotal + g.cipherTotal := by
  rw [g.pressure_eq,slots,by_cells]
  simp only [g.key_test,g.cipher_test,sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold keyTotal
    iterate 9
      rw [move_pair]
      refine expect_congr rfl fun _ _ => ?_
    simp only [ordered,← mul_sum,sum_sub_distrib,keySide]
  · unfold cipherTotal
    iterate 2
      rw [move_pair]
      refine expect_congr rfl fun _ _ => ?_
    simp only [← mul_sum]

theorem bound_coupled :
    (diagonal g.S g.W g.D g.N g.q g.L g.A g.z g.k)^2 ≤
      2 * mixed g.S g.W g.D g.N g.q g.L g.A g.z g.k + 2 * (g.keyTotal + g.cipherTotal) := by
  rw [← g.pressure_coupled,g.pressure_eq]
  exact g.diagonal_bound

end Run

section Original
open Phase.Private Phase.Private.Window Levels.Family Cslib
open scoped NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r h : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def original (S : Setup P bits) (W : Wire P) (m q r : ℕ → ℕ)
    (A : Indexed.Family TrialRun.Memory) (z k : ℕ) : Run P bits TrialRun.Memory :=
  ⟨S,W,Varying.height q,Scalar.poolSize m q,q,TrialTape.length S m q (Varying.height q) r,A,z,k⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem program_coupled (p : Inputs S W m q r) (hk : HKR S W)
    (err : Negligible S.honestError) (hh : ∀ z, 0 < h z)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (a : Machine.Program) :
    let T := Fields.Machine.tagged a (channel S W m) W q r
    ∃ A : Indexed.Family TrialRun.Memory,
      Indexed.Time TrialRun.memCode A ∧ Record.Original.ImplementsFamily S W T A ∧
      ((∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
        ∀ z k, 1 ≤ k → k ≤ q z+2 →
          let g := original S W m q r A z k
          g.keyTotal + g.cipherTotal ≤ ε z) → FlexSecure hh S T) := by
  intro T
  obtain ⟨A,fast,valid,close⟩ := residual_program p hk err hh room a
  refine ⟨A,fast,valid,?_⟩
  rintro ⟨ε,hε,small⟩
  apply close (fun _ _ _ _ _ _ => 1) (fun _ => 1) (.const 1) (fun _ _ _ _ _ _ => by norm_num)
  refine ⟨fun z => NNReal.sqrt (ε z),hε.sqrt,?_⟩
  intro z k pos up
  let g := original S W m q r A z k
  have hb := g.pressure_bounds
  rw [g.pressure_coupled] at hb
  rw [← Real.norm_eq_abs,← coe_nnNorm,NNReal.coe_le_coe]
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe,NNReal.coe_pow,coe_nnNorm,Real.norm_eq_abs,sq_abs]
  exact hb.trans (small z k pos up)

end Original

#print axioms Run.redraw
#print axioms Run.key_test
#print axioms Run.pressure_coupled
#print axioms Run.bound_coupled
#print axioms program_coupled

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
