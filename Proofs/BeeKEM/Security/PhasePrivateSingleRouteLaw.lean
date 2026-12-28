module

public import Proofs.BeeKEM.Security.PhasePrivateSingleRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

namespace Plan

variable {U R X I Ω S : Type}
    (F : Plan U R X I) [DecidableEq I] [Fintype I]
    (G : Game U Ω S R) (k : Nat)

theorem split (ω : Ω) (j : Nat) (s : S) (x : X)
    (a : Strategy U R) (one : Single.Within a 1) (f : Transcript U → ℝ) :
    diff (fun b ↦ f (G.execute k ω (fun _ ↦ b) j s a)) =
      ∑ i, diff (fun b ↦ f (G.execute k ω (fun _ ↦ b) j s ((F.policy i).guard false x a))) := by
  induction a generalizing j s x f with
  | stop => simp only [diff,Live.Monitor.Policy.guard,Game.execute,sub_self,Finset.sum_const_zero]
  | ask r next ih =>
    by_cases free : r.cost = 0
    · let z := G.call k ω s r none
      rw [Single.Within,free,Nat.sub_zero] at one
      have go (i : I) : ((F.policy i).allow x r).value = true :=
        (F.admit_eq i _ _).mpr (.inl free)
      simp only [Live.Monitor.Policy.guard,go,↓reduceIte,Game.execute,free,Nat.add_zero]
      exact ih z.reply j z.state (F.step x r z.reply).value (one.2 z.reply)
        (fun t ↦ f (t.record r z))
    · simp only [F.pass _ x r next free one]
      rw [Finset.sum_eq_single (F.key x r).value]
      · simp only [↓reduceIte]
      · intro i _ ne
        simp only [Ne.symm ne,↓reduceIte,diff,Game.execute,sub_self]
      · simp

theorem run (A : Game.Player U R) (one : Once A) (ω : Ω) (f : Transcript U → ℝ) :
    diff (fun b ↦ f (G.run A k (fun _ ↦ b) ω)) =
      ∑ i, diff (fun b ↦ f (G.run (F.trim i A) k (fun _ ↦ b) ω)) :=
  F.split G k ω 0 _ (F.boot (G.init k ω).2).value _ (one _) f

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem probability (A : Game.Player U R) (one : Once A)
    (meas : ∀ (B : Game.Player U R) (b : Bool),
      MeasurableSet {ω | Game.Accept k true (G.run B k (fun _ ↦ b) ω)}) :
    diff (fun b ↦ G.outputProb μ A k true (fun _ ↦ b)) =
      ∑ i, diff (fun b ↦ G.outputProb μ (F.trim i A) k true (fun _ ↦ b)) := by
  classical
  let v := Set.indicator {t : Transcript U | Game.Accept k true t} (fun _ ↦ (1 : ℝ))
  let score := fun (B : Game.Player U R) (b : Bool) (ω : Ω) ↦ v (G.run B k (fun _ ↦ b) ω)
  have ind (B : Game.Player U R) (b : Bool) :
      score B b = Set.indicator {ω | Game.Accept k true (G.run B k (fun _ ↦ b) ω)}
        (1 : Ω → ℝ) := by
    funext ω
    change _ = Set.indicator _ (fun _ ↦ (1 : ℝ)) ω
    simp only [v,score,Set.indicator_apply,Set.mem_ofPred_eq]
  have ok (B : Game.Player U R) (b : Bool) : Integrable (score B b) μ := by
    rw [ind]
    exact (integrable_const (1 : ℝ)).indicator (meas B b)
  have eq (B : Game.Player U R) :
      diff (fun b ↦ G.outputProb μ B k true (fun _ ↦ b)) =
        ∫ ω, diff (fun b ↦ score B b ω) ∂μ := by
    unfold diff
    rw [integral_sub (ok B true) (ok B false),ind,ind,
      integral_indicator_one (meas B true),integral_indicator_one (meas B false)]
    rfl
  simp only [eq]
  have int (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun ω ↦ diff (fun b ↦ score (F.trim i A) b ω)) μ :=
    (ok (F.trim i A) true).sub (ok (F.trim i A) false)
  rw [← integral_finsetSum _ int]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ F.run G k A one ω v)

end Plan

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route
