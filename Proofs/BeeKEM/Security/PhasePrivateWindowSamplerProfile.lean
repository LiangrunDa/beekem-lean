module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerMomentMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

namespace Profile

open Lottery.Retry (hits misses failed)
open Finset
open Tally (yes portion margin distance)
open scoped ENNReal

variable {w n d e : Nat}

theorem failure_card (p : Fin w → Bool) (n : Nat) :
    (failed p n).card = (w-(hits p).card)^n := by
  have sub : w-(hits p).card = (misses p).card := by
    have := Lottery.Retry.split p
    omega
  rw [sub]
  let f : failed p n → (Fin n → misses p) := fun v i ↦
    ⟨_, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp v.property).2 i⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq
      apply Subtype.ext
      apply finFunctionFinEquiv.symm.injective
      exact funext fun i ↦ congrArg Subtype.val (congrFun eq i)
    intro g
    let v := finFunctionFinEquiv (fun i ↦ (g i).val)
    have eq : finFunctionFinEquiv.symm v = fun i ↦ (g i).val := by simp [v]
    have vin : v ∈ failed p n := by
      refine mem_filter.mpr ⟨mem_univ _,fun i ↦ ?_⟩
      rw [eq]
      exact (mem_filter.mp (g i).property).2
    refine ⟨⟨v,vin⟩,funext fun i ↦ Subtype.ext ?_⟩
    exact congrFun eq i
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_congr (Equiv.ofBijective f bij)

noncomputable def survival (w n t : Nat) : ℝ := ((w-t : Nat) : ℝ)^n / (w:ℝ)^n

theorem survival_zero (hw : 0 < w) (n : Nat) : survival w n 0 = 1 := by
  simp [survival,div_self (pow_ne_zero n (by positivity : (w : ℝ) ≠ 0))]

theorem nonneg (w n t : Nat) : 0 ≤ survival w n t := by unfold survival; positivity

theorem anti (w n : Nat) : Antitone (survival w n) := by
  intro a b h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le_sub_left h w) _

def limit (w d : Nat) := (w-1)/d + 1

theorem limit_le (hw : 0 < w) (d : Nat) : limit w d ≤ w := by
  have := Nat.div_le_self (w-1) d
  unfold limit
  omega

theorem lt_limit (hw : 0 < w) (hd : 0 < d) (t : Nat) :
    t < limit w d ↔ d*t < w := by
  rw [limit,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hd,mul_comm]
  omega

theorem small (hw : 0 < w) (hd : 0 < d) (e : Nat) :
    survival w (d*e) (limit w d) ≤ 1/(2:ℝ)^e := by
  let p := Bucket.threshold (u := w) (limit w d)
  have card : (hits p).card = limit w d := Bucket.count_threshold (limit_le hw d)
  have dense : Lottery.Retry.Dense d p := by
    rw [Lottery.Retry.Dense,card,← not_lt,← lt_limit hw hd]
    exact lt_irrefl _
  have le := Lottery.Retry.count hd dense e
  rw [failure_card,card] at le
  rw [survival,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast le

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
