module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide SingleChallenge
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer ConcurrentPair)
open Growing Live.Wave Wide.Select.Common.Pack
open Growing.All (People second guests covers)
open LocalCycles
open LocalCycles.Meter (Program)
open Cost (Tick)
open HeldOut (Trace)

variable {P : Suite} {m n d j r k : Nat}

abbrev Inbox (P : Suite) (n m : Nat) := Observe P (n+1) (m+1)

def scan : Inbox P n m → Tick (List Bool)
  | [] => ⟨[],2⟩
  | y :: ys =>
    let s := scan ys
    match secret y with
    | none => ⟨s.value,s.steps+4⟩
    | some b => ⟨b 0 :: s.value,s.steps+6⟩

def seen (h : Inbox P n m) := (LocalCycles.received h).map fun y ↦ y 0

theorem scan_value (h : Inbox P n m) : (scan h).value = seen h := by
  induction h with
  | nil => rfl
  | cons y ys ih =>
    rw [scan,seen,LocalCycles.received,List.filterMap_cons]
    cases secret y <;> simp only [ih,seen,LocalCycles.received,List.map_cons]

theorem scan_cost (h : Inbox P n m) :
    (scan h).value.length ≤ h.length ∧ (scan h).steps ≤ 6*h.length+2 := by
  induction h with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons y ys ih =>
    rw [scan,List.length_cons]
    split <;> simp only [List.length_cons] <;> omega

def collect (h : Inbox P n m) : Tick (List Bool) :=
  let z := scan h
  ⟨z.value.reverse,z.steps+4*z.value.length+2⟩

theorem collect_value (h : Inbox P n m) : (collect h.reverse).value = seen h := by
  simp [collect,scan_value,seen,LocalCycles.received,List.filterMap_reverse]

theorem collect_cost (h : Inbox P n m) :
    (collect h).value.length ≤ h.length ∧ (collect h).steps ≤ 10*h.length+4 := by
  have := scan_cost h
  simp only [collect,List.length_reverse]
  omega

def atBit (xs : List Bool) (j : Nat) : Bool := xs[j]?.getD false

def user (m : Nat) (xs : List Bool) :=
  let j := xs.length-1
  let u : People m := select j (atBit xs j)
  (⟨u,Growing.All.covers u⟩ : {u // u ∈ 0 :: second m :: guests m})

def pick (h : Inbox P n m) := user m (seen h)

def judge (branch : Mark m) (h : Inbox P n m) :=
  vote branch (atBit (seen h)) ((seen h).length - 1)

def program (P : Suite) (n m r d : Nat) (branch : Mark m) : Program P (n+1) (m+1) where
  first := 0
  second := second m
  xs := guests m
  good := Growing.All.distinct m
  wait := r
  rounds := rounds m d
  select h :=
    let z := collect h
    let j := z.value.length-1
    ⟨user m z.value,z.steps+(tick m j).steps+6*z.value.length+14⟩
  finish h :=
    let z := collect h
    ⟨vote branch (atBit z.value) (z.value.length-1),z.steps+9*z.value.length+14⟩

def dispatch (P : Suite) (n m r d : Nat) (branch : Mark m) : Dispatch P (n+1) (m+1) :=
  ⟨fun _ ↦ ⟨program P n m r d branch,12*(m+2)+10⟩⟩

theorem dispatch_player (P : Suite) (n m r d : Nat) (branch : Mark m) :
    (dispatch P n m r d branch).player =
      LocalCycles.adaptive 0 (second m) (guests m) r (rounds m d) pick (judge branch) := by
  have p : (program P n m r d branch).pick = pick := by
    funext h
    simp only [Program.pick,program,collect_value,pick]
  have b : (program P n m r d branch).judge = judge branch := by
    funext h
    simp only [Program.judge,program,collect_value,judge]
  change (program P n m r d branch).player = _
  rw [Program.player,p,b]
  rfl

def budget (m r d : Nat) := LocalCycles.cost m r (rounds m d)

def price (m q : Nat) := 12*(m+2)+24*(q+2)+32

theorem fits (P : Suite) (n m r d : Nat) (branch : Mark m) :
    (dispatch P n m r d branch).Fits (budget m r d + 1) (price m (budget m r d)) := by
  intro y
  refine ⟨by simp only [dispatch,price]; omega,?_,?_⟩
  · simp only [dispatch,program,Program.budget,Growing.All.size,budget,Nat.le_succ]
  intro h len
  have low := collect_cost h
  simp only [dispatch,program,price,tick_price]
  constructor <;> omega

structure Matches (h : Inbox P n m) (v : Nat → Bool) (j : Nat) : Prop where
  size : (seen h).length = j+1
  bits : ∀ i ≤ j, atBit (seen h) i = v i

variable {h ys : Inbox P n m} {v : Nat → Bool} {key : Bits (n+1)}

theorem Matches.who (ok : Matches h v j) : (pick h).val = select j (v j) := by
  simp only [pick,user,ok.size,Nat.add_sub_cancel,ok.bits j le_rfl]

theorem Matches.answer (ok : Matches h v j) (bound : 2*(m+2) ≤ j)
    (branch : Mark m) : judge branch h = vote branch v j := by
  rw [judge,ok.size,Nat.add_sub_cancel]
  cases branch with
  | none => exact ok.bits _ le_rfl
  | some t =>
    have room : 2*t.1.val ≤ j := by have := t.1.isLt; omega
    simp only [vote,ok.bits _ room,ok.bits _ le_rfl]

theorem Matches.append (ok : Matches h v j) (new : LocalCycles.received ys = [key]) :
    Matches (h ++ ys) (Function.update v (j+1) (key 0)) (j+1) := by
  have plus : seen (h ++ ys) = seen h ++ [key 0] := by
    rw [seen,LocalCycles.received,List.filterMap_append,←LocalCycles.received,←LocalCycles.received,new,List.map_append]
    rfl
  refine ⟨by rw [plus,List.length_append,ok.size]; rfl,fun i hi ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · rw [Function.update_self,plus,atBit,List.getElem?_append_right (by rw [ok.size]),
      ok.size,Nat.sub_self]
    rfl
  rw [Function.update_of_ne lt.ne,plus,atBit,List.getElem?_append_left (by rw [ok.size]; exact lt)]
  exact ok.bits _ (Nat.le_of_lt_succ lt)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
