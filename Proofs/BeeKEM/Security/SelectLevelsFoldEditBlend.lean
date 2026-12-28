module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditDemand
public import Proofs.BeeKEM.Security.SelectLevelsFoldEditCharge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

open Turns (demand mem_demand want mem_want bans mem_bans atSlot)
open TracePlan (required)
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (author author_of author_same Chart same_slot)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {M : Mask m q} {C : Script m q R}

def blend (flag : User m → Bool) (yes base : Policy m q) : Policy m q where
  initial b := if flag b then yes.initial b else base.initial b
  rows t j := if flag (author t j) then yes.rows t j else base.rows t j
  past j t u eq := by
    rw [author_same eq,yes.past j t u eq,base.past j t u eq]

variable {flag : User m → Bool} {yes base : Policy m q}

theorem read_blend (run : Replay.RealLog q hh k t) :
    demand ((blend flag yes base).atLog t) t b =
      if flag b then demand (yes.atLog t) t b else demand (base.atLog t) t b := by
  have step (j : Slot q) (rot : Query.update b (j.val+1) ∈ t.log) :
      ((blend flag yes base).atLog t).row j =
        if flag b then (yes.atLog t).row j else (base.atLog t).row j := by
    simp only [Policy.atLog,Policy.mask,blend,author_of run rot]
  split <;> rename_i bit
  · ext r
    rw [mem_demand,mem_demand]
    refine or_congr (by simp [Policy.atLog,Policy.mask,blend,bit]) (exists_congr fun j ↦ ?_)
    by_cases rot : Query.update b (j.val+1) ∈ t.log
    · rw [step j rot,ite_eq_left bit]
    simp [rot]
  ext r
  rw [mem_demand,mem_demand]
  refine or_congr (by simp [Policy.atLog,Policy.mask,blend,bit]) (exists_congr fun j ↦ ?_)
  by_cases rot : Query.update b (j.val+1) ∈ t.log
  · rw [step j rot,ite_eq_right bit]
  simp [rot]

noncomputable def replace (C : Script m q R) (base : Policy m q) : Policy m q :=
  blend (fun b ↦ decide (enabled C b)) (chart q (denies (unpack C))).policy base

theorem read_replace (run : Replay.RealLog q hh k t) :
    demand ((replace C base).atLog t) t b =
      if enabled C b then demand ((chart q (denies (unpack C))).policy.atLog t) t b
      else demand (base.atLog t) t b := by
  simp only [replace,read_blend run,decide_eq_true_eq]

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
