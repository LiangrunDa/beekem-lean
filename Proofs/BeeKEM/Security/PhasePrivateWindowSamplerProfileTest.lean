module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileBound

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

variable {v a : Nat}

def miss (p : Fin w → Bool) (j : Fin (w^n)) := decide (∀ i, p (finFunctionFinEquiv.symm j i) = false)

theorem failure_eq (p : Fin w → Bool) (n : Nat) :
    Learning.rate (miss (n := n) p) = survival w n (hits p).card := by
  have eq : hits (miss (n := n) p) = failed p n := by
    ext j
    simp only [hits,failed,mem_filter,miss,decide_eq_true_eq]
  rw [Learning.rate,eq,failure_card,survival,Nat.cast_pow,Nat.cast_pow]

theorem interchange {r : Nat} (p : Fin r → Fin w → Bool) :
    mean (fun j : Fin (w^n) ↦ Learning.rate (fun u ↦ miss (p u) j)) =
      mean (fun u ↦ survival w n (hits (p u)).card) := by
  simp only [← failure_eq]
  simp only [Learning.rate, hits, Finset.natCast_card_filter, mean, ← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]

theorem combined {r : Nat} (T : Fin r × Fin v → Nat) (w n : Nat) :
    mean (fun j ↦ mean (fun u ↦ survival w n (T (j,u)))) =
      average (survival w n) T := by
  simp only [average,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,mean,← Finset.sum_div]
  rw [div_div,mul_comm]

def test {m : Nat} (k : Nat) (t : Transcript (User m)) (p : Fin w → Bool)
    (i : Fin w) : Bool := !verdict k t || p i

theorem miss_iff {m : Nat} (k : Nat) (t : Transcript (User m)) (p : Fin w → Bool)
    (j : Fin (w^n)) (pos : 0 < n) :
    miss (test k t p) j = true ↔
      Game.Accept k true t ∧ ∀ i, p (finFunctionFinEquiv.symm j i) = false := by
  rw [miss,decide_eq_true_eq]
  simp only [test,Bool.or_eq_false_iff,Bool.not_eq_false',
    verdict,Bool.and_eq_true,Cost.check_iff,Game.Accept]
  constructor
  · intro h
    exact ⟨(h ⟨0,pos⟩).1,fun i ↦ (h i).2⟩
  exact fun h i ↦ ⟨h.1,h.2 i⟩

theorem low_iff {m : Nat} (k : Nat) (t : Transcript (User m)) (p : Fin w → Bool)
    (ha : a < w) :
    (hits (test k t p)).card ≤ a ↔ Game.Accept k true t ∧ (hits p).card ≤ a := by
  have e : verdict k t = true ↔ Game.Accept k true t := by
    simp only [verdict,Bool.and_eq_true,Cost.check_iff,Game.Accept]
  rw [← e]
  cases h : verdict k t <;> simp [test,h,hits,not_le.mpr ha]

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
