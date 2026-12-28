module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferGoal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

open Storage.Many (Follows)
open OperationTrace (Same)
open Adaptive (Policy)

namespace Native

variable {B : Fin N → Policy m q}

def present (h : Nat) (i : Slot q) (t : Transcript (User m)) :=
  (BoundedProfile.least h i t).value.isSome = true

theorem ready (hh : 0 < h) (yes : present h i t) :
    (Replay.anchor t.log).value ≤ q+1 ∧ TracePlan.Feasible h i t := by
  obtain ⟨M,eq⟩ := Option.isSome_iff_exists.mp yes
  refine ⟨?_,(AncestorCheck.recovered hh eq).1⟩
  by_contra big
  simp [BoundedProfile.least,big] at eq

theorem present_of_hit (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    present h i t := by
  rw [present,BoundedProfile.least_some hh (Family.FinalTests.anchor_bound run)
    (Cone.feasible run hit.2.2)]
  rfl

def Closed (B : Fin N → Policy m q) : Prop :=
  ∀ ⦃t r⦄, Follows t r → ∀ a, ∃ b, (B b).atLog r = (B a).atLog t

def All (B : Fin N → Policy m q) (hh : 0 < h) (k : Nat) (t : Transcript (User m)) :=
  ∀ i : Slot q, Screen.Marked i.val t → present h i t → ∃ a, Covers ((B a).atLog t) hh k i t

theorem All.moves (closed : Closed B) (sim : Follows t r) (yes : All B hh k t) : All B hh k r := by
  have same : Same t r := ⟨sim.dag.symm,Phase.events sim.edits⟩
  intro i hit ok
  rw [present,← same.least hh] at ok
  obtain ⟨a,safe,sub⟩ := yes i (sim.asked _ hit) ok
  obtain ⟨b,eq⟩ := closed sim a
  refine ⟨b,?_⟩
  rw [Covers,eq,← same.required hh,← Phase.outsideWallet_iff sim.edits]
  exact ⟨safe,sub⟩

theorem probe (F : Mask m q) (hh : 0 < h) (yes : present h i t) :
    (Fold.probe F hh k i t).value = true ↔ Covers F hh k i t := by
  obtain ⟨small,feasible⟩ := ready hh yes
  simp only [Fold.probe,Select.Meter.Log.extract_value,Lottery.Audit.wallet_value,
    Charge.scan_value F hh t small,Bool.and_eq_true,Scan.outsideWallet_iff,decide_eq_true_eq,
    pick_full hh,and_iff_right feasible,Covers]

theorem search (D : Fin N → Mask m q) (hh : 0 < h) (yes : present h i t) :
    (Fold.find hh k i t D).value.isSome = true ↔ ∃ a, Covers (D a) hh k i t := by
  simp only [Fold.find_value,List.find?_isSome,List.mem_finRange,true_and,probe _ hh yes]

end Native

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
