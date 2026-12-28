module

public import Proofs.BeeKEM.PPT.Frontier.PorchTime

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Porch

open Intake

open Phase.Private.Window
open Moving (size)

open scoped Classical

section
variable {M Q n h : Nat} {V : Suite} {i : Wide.Slot Q} {k : Nat}
    {t : Transcript (User M)} {hh : 0 < h}

def Visited (t : Transcript (User M)) (x : User M) : Prop :=
  Query.compromise x ∅ ∈ t.log.takeWhile early

def Existing (Q k : Nat) (t : Transcript (User M)) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (k ≤ Scan.later t.log s x (Scan.lastAdd t.log s x) ∨ Visited t x) ∧
    ∀ j : Wide.Slot Q, j.val+1 ∈ s → Query.update x (j.val+1) ∈ t.log →
      k ≤ Scan.issuedAfter t.log s x (j.val+1)

def Enough (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) : Prop :=
  Existing Q k t ∧ ∀ x, (Levels.TracePlan.required hh i t).initial x = true → ¬Visited t x

theorem covers_iff_enough (F : Mask M Q) (init : ∀ x, F.initial x = false ↔ Visited t x)
    (rows : F.row = fun _ ↦ true) :
    Covers F hh k i t ↔ Enough hh k i t := by
  constructor
  · rintro ⟨safe,sub⟩
    constructor
    · intro x s leak
      obtain ⟨a,b⟩ := safe x s leak
      refine ⟨?_,fun j ↦ b j (congrFun rows j)⟩
      by_cases no : F.initial x = false
      · exact Or.inr ((init x).mp no)
      exact Or.inl (a (Bool.eq_true_of_not_eq_false no))
    exact fun x yes used ↦ Bool.noConfusion ((sub.1 x yes).symm.trans ((init x).mpr used))
  rintro ⟨old,clear⟩
  refine ⟨?_,⟨fun x on ↦ Bool.eq_true_of_not_eq_false (mt (init x).mp (clear x on)),
    fun j _ ↦ congrFun rows j⟩⟩
  intro x s leak
  obtain ⟨a,b⟩ := old x s leak
  exact ⟨fun yes ↦ a.resolve_right (fun used ↦ Bool.noConfusion
    (yes.symm.trans ((init x).mpr used))),fun j _ ↦ b j⟩

theorem Enough.of_full (positive : 1 ≤ k) (old : Existing Q k t) (full : Cuts.Full hh k i t) :
    Enough hh k i t := by
  refine ⟨old,fun x on mem ↦ ?_⟩
  have held := ((Levels.TracePlan.full_iff hh).mp full).2
  have leak : Query.compromise x ∅ ∈ t.log :=
    (show t.log.takeWhile early <+: t.log from List.takeWhile_prefix early).subset mem
  have lower := (held x ∅ leak).1 on
  rw [Levels.TracePlan.no_later (by simp)] at lower
  omega

theorem Enough.of_prefix (before : ∀ x s, Query.compromise x s ∈ t.log → s = ∅ ∧ Visited t x)
    (apart : ∀ x, (Levels.TracePlan.required hh i t).initial x = true → ¬Visited t x) :
    Enough hh k i t := by
  refine ⟨fun x s req ↦ ?_,apart⟩
  obtain ⟨rfl,seen⟩ := before x s req
  exact ⟨.inr seen,fun _ mem ↦ (Finset.notMem_empty _ mem).elim⟩

end

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
