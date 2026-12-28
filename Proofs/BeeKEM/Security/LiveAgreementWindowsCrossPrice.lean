module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossPlans
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDPanelMeter

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open Phase.Traffic

namespace Script

open Phase.Learning.BatchFit

namespace Table

open Cost (Tick scanBound ViewBound)
open Common.Pack.Meter (Routine)

variable (T : Table m q B) {c : Fin B}

def one (c : Fin B) (read : Mask m q → Bool) (i : Wide.Slot q) : Tick Bool :=
  match T.atRow c i with
  | none => ⟨false,6⟩
  | some qs =>
    let xs := Guard.complete qs
    let v := Frontier.Work.replay none xs
    let need := Lottery.Audit.least (Syntax.dag v.value) (Guard.complete xs) i
    ⟨read need.value,v.steps+8*(m+1)+need.steps+10⟩

def ask (c : Fin B) (read : Mask m q → Bool) : Tick Bool :=
  let v := Cost.someOf (List.finRange (q+1)) (T.one c read)
  ⟨v.value,v.steps+4*(q+1)+2⟩

theorem one_value (c : Fin B) (read : Mask m q → Bool) (i : Wide.Slot q) :
    (T.one c read i).value = (T.atRow c i).any (fun xs ↦ read (mask i xs)) := by
  unfold one
  cases T.atRow c i with
  | none => rfl
  | some xs =>
    simp only [Frontier.Work.replay_value,Lottery.Audit.least_value]
    rfl

theorem ask_value (c : Fin B) (read : Mask m q → Bool) :
    (T.ask c read).value = T.bit c read := by
  apply Bool.eq_iff_iff.mpr
  simp only [ask,bit,Cost.someOf_true,List.any_eq_true,T.one_value]

def routine : Routine T.online where
  initial c x := T.ask c fun M ↦ M.initial x
  read c i _ := T.ask c fun M ↦ M.row i
  initial_value c x := T.ask_value c (fun M ↦ M.initial x)
  read_value c i _ := T.ask_value c (fun M ↦ M.row i)

def work (m q : Nat) :=
  15*(m+1+(q+1))+1+8*(m+1)+Lottery.Audit.leastBound m q (m+1+(m+1+(q+1)))+10

def load (q B : Nat) := B*(q+1)*(8*(q+1)+8)+1

def charge (m q B : Nat) := scanBound (q+1) (work m q)+4*(q+1)+2+load q B

def prepare : Tick (Routine T.online) := ⟨T.routine,load q B⟩

variable {T}

theorem Small.one_steps (ok : T.Small) (c : Fin B) (read : Mask m q → Bool) (i : Wide.Slot q) :
    (T.one c read i).steps ≤ work m q := by
  unfold one
  cases h : T.atRow c i with
  | none => exact (show 6 ≤ 10 by decide).trans (Nat.le_add_left _ _)
  | some qs =>
    obtain ⟨len,fixed⟩ := ok c i qs h
    have a : (Guard.complete qs).length ≤ m+1+(q+1) := by
      simpa only [Guard.complete,List.length_append,List.length_map,List.length_finRange]
        using Nat.add_le_add_left len (m+1)
    have b : (Guard.complete (Guard.complete qs)).length ≤ m+1+(m+1+(q+1)) := by
      simpa only [Guard.complete,List.length_append,List.length_map,List.length_finRange]
        using Nat.add_le_add_left a (m+1)
    have v : ViewBound (Guard.complete (Guard.complete qs)) (m+1+(m+1+(q+1))) := by
      intro x s leak
      rw [Guard.complete_leak,Guard.complete_leak,← fixed] at leak
      have no := (List.mem_filter.mp leak).2
      contradiction
    refine Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right ?_ _)
        (Lottery.Audit.least_steps _ _ i b v)) 10
    rw [Frontier.Work.replay_steps]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 15 a) 1

theorem Small.ask_steps (ok : T.Small) (c : Fin B) (read : Mask m q → Bool) :
    (T.ask c read).steps ≤ charge m q B :=
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.someOf_steps List.length_finRange.le (fun i _ ↦ ok.one_steps c read i))
    (4*(q+1))) 2) (Nat.le_add_right _ _)

theorem Small.within (ok : T.Small) : T.prepare.steps ≤ charge m q B ∧
    T.prepare.value.Within (charge m q B) :=
  ⟨Nat.le_add_left _ _,fun c x ↦ ok.ask_steps c (fun M ↦ M.initial x),
    fun c i _ _ _ ↦ ok.ask_steps c (fun M ↦ M.row i)⟩

theorem charge_poly {m q B : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pB : PolyBound B) : PolyBound (fun z ↦ charge (m z) (q z) (B z)) :=
  let one := PolyBound.const 1
  let eight := PolyBound.const 8
  let users := pm.add one
  let rows := pq.add one
  let shelf := ((pB.mul rows).mul ((eight.mul rows).add eight)).add one
  let play := (((PolyBound.const 15).mul (users.add rows)).add one).add (eight.mul users)
  let close := Lottery.Audit.least_poly pm pq (users.add (users.add rows))
  let any := Cost.scan_poly rows ((play.add close).add (PolyBound.const 10))
  ((any.add ((PolyBound.const 4).mul rows)).add (PolyBound.const 2)).add shelf

end Table
end Script

end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
