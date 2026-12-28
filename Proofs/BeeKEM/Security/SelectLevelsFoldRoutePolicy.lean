module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRouteUpper

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Assignment

open RunBook.Repair (charge units wrong expense fits)
open Online.Adaptive (Policy Reader)

variable {R L k w : Nat} {b : User m} {α : Type}

open Turns (demand mem_demand want bans)
open Online (Covers)
open Online.Adaptive.Ordinal (author author_of author_same)

variable {hh : 0 < h} {i j : Slot q} {t : Transcript (User m)}
    {F : Fin n → Policy m q} {x : Route m n}

def mix (F : Fin n → Policy m q) (x : Route m n) : Policy m q where
  initial b := (F (x b)).initial b
  rows t j := (F (x (author t j))).rows t j
  past j t u eq := by
    rw [author_same eq,(F (x (author u j))).past j t u eq]

theorem read_mix (run : Replay.RealLog q hh k t) :
    demand ((mix F x).atLog t) t b = demand ((F (x b)).atLog t) t b := by
  ext r
  rw [mem_demand,mem_demand]
  refine or_congr Iff.rfl (exists_congr fun j ↦ ?_)
  by_cases rot : Query.update b (j.val+1) ∈ t.log
  · simp only [Policy.atLog,Policy.mask,mix,author_of run rot]
  simp [rot]

def choices (F : Fin n → Policy m q) (hh : 0 < h) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) (b : User m) :=
  univ.filter fun a ↦ b ∉ wrong (F a) hh k i t

def label (F : Fin n → Policy m q) (R : Nat) (hh : 0 < h) (k : Nat)
    (i : Slot q) (t : Transcript (User m)) : Pattern m n R :=
  (choices F hh k i t,fun b ↦ trim R (units (want hh i t b) (bans k t b)))

theorem weights (F : Fin n → Policy m q) (R : Nat) (hh : 0 < h) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) : positive (label F R hh k i t) := by
  intro b
  simp [label,trim,units]

theorem missed_eq (F : Fin n → Policy m q) (R : Nat) (x : Route m n)
    (run : Replay.RealLog q hh k t) (i : Slot q) :
    missed (label F R hh k i t) x = wrong (mix F x) hh k i t := by
  ext b
  rw [missed_iff]
  simp only [label,choices,mem_filter,mem_univ,true_and,wrong,RunBook.Repair.mem_errors,
    not_not,read_mix run]

theorem valid_iff (run : Replay.RealLog q hh k t) :
    valid (label F R hh k i t) x ↔ expense (mix F x) hh k i t ≤ R := by
  rw [valid,missed_eq F R x run i]
  exact trim_sum (fun b ↦ units (want hh i t b) (bans k t b)) _ R

end Assignment

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
