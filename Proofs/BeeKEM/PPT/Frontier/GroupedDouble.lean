module

public import Proofs.BeeKEM.PPT.Frontier.GroupedConflict

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Grouped

variable {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}
open TracePlan (roster chosen required)
open Exposure (wallet)
open ScreenLog (masked)
open Neighborhood (Coord)
open Finset Classical

def both : Finset Nat := {0,1}

private theorem projection {M : Nat} (small : M ≤ 1) (lo : 0 < k) (d : Nat)
    (l : List (Query (User M))) : ScreenLog.project (mask user k both) d l = l := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    rw [ScreenLog.project,ih]
    cases a <;> try rfl
    rename_i x s
    have mem : x.val ∈ both := by
      rw [both,mem_insert,mem_singleton]
      omega
    simp [ScreenLog.send,mask,user,mem,lo.ne']

theorem complete (m q : Nat → Nat) {z : Nat} (small : m z ≤ 1) :
    Complete m q user both z := by
  intro _ _ x hx
  rw [user,both,mem_insert,mem_singleton]
  omega

theorem whole_log (small : M ≤ 1) (lo : 1 ≤ k) :
    masked (mask user k both) t = t := by
  rw [masked,projection small lo]

def excluded (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :=
  Initial k i t 0 ∨ Initial k i t 1

variable (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t)
include run hit

theorem identify_two (lo : 1 ≤ k) (few : M ≤ 1) :
    let D := domain hh user both k i t
    (both = D ↔ ¬ excluded k i t) ∧
    ({0} = D ↔ Initial k i t 1) ∧
    ({1} = D ↔ Initial k i t 0) ∧
    ∅ ≠ D := by
  intro D
  have h0 : 0 ∈ D ↔ ¬ Initial k i t 0 := by rw [duo_mem run hit lo few]; simp [both]
  have h1 : 1 ∈ D ↔ ¬ Initial k i t 1 := by rw [duo_mem run hit lo few]; simp [both]
  have sub : D ⊆ ({0,1} : Finset Nat) := filter_subset _ _
  have disjoint : Initial k i t 0 → Initial k i t 1 → False :=
    fun x y ↦ Nat.zero_ne_one (initial_unique run hit few x y)
  have ex : D = (if Initial k i t 0 then {1} else if Initial k i t 1 then {0} else both) := by
    ext x
    by_cases hx : x = 0 ∨ x = 1
    · rcases hx with rfl | rfl
      · rw [h0]; split_ifs <;> simp [both] <;> tauto
      · rw [h1]; split_ifs <;> simp [both] <;> tauto
    have no : x ∉ D := fun h ↦ hx (by simpa using sub h)
    push Not at hx
    split_ifs <;> simp [both,no,hx.1,hx.2]
  rw [ex,excluded]
  have e0 : both ≠ ({0} : Finset Nat) := by decide
  have e1 : both ≠ ({1} : Finset Nat) := by decide
  have empty : ∅ ≠ both := by decide
  split_ifs <;> simp [e0,e1,Ne.symm e0,Ne.symm e1,empty] <;> tauto

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
