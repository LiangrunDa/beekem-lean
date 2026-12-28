module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingActorSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

open IdealSecret Wide SingleChallenge
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer ConcurrentPair)
open Growing Live.Wave Wide.Select.Common.Pack
open LocalCycles
open LocalCycles.Meter (Program)
open Cost (Tick)
open HeldOut (Trace)

variable {P : Suite} {n d j r k : Nat}

abbrev Member := User 2

def people : List Member := [0,1,2]

theorem everyone (a : Member) : a ∈ people := by decide +revert

theorem distinct : people.Nodup := by decide

def alternate (b : Bool) : Member := if b then 2 else 1

def next (j : Nat) (b : Bool) : Member :=
  if j = 1 then 0 else if j = 3 then 1 else if j = 5 then 2 else alternate b

def vote (branch : Option Bool) (first last : Bool) : Bool :=
  match branch with
  | none => last
  | some b => (first == b) && last

structure Seen where
  count : Nat
  first : Bool
  latest : Bool

def Seen.push (v : Seen) (b : Bool) : Seen :=
  ⟨v.count + 1,if v.count = 0 then b else v.first,b⟩

def scan : Observe P (n+1) 2 → Tick Seen
  | [] => ⟨⟨0,false,false⟩,3⟩
  | y :: ys =>
    let s := scan ys
    match secret y with
    | none => ⟨s.value,s.steps+4⟩
    | some v => ⟨s.value.push (v 0),s.steps+10⟩

theorem scan_cost (h : Observe P (n+1) 2) : (scan h).steps ≤ 10*h.length+3 := by
  induction h with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [scan,List.length_cons]
    split <;> dsimp only <;> omega

def summary : List (Bits (n+1)) → Seen
  | [] => ⟨0,false,false⟩
  | v :: vs => (summary vs).push (v 0)

theorem scan_value (h : Observe P (n+1) 2) : (scan h).value = summary (LocalCycles.received h) := by
  induction h with
  | nil => rfl
  | cons y ys ih =>
    rw [scan,LocalCycles.received,List.filterMap_cons]
    cases secret y <;> simp only [summary,ih,LocalCycles.received]

def observe (h : Observe P (n+1) 2) : Seen := (scan h.reverse).value

theorem append {h ys : Observe P (n+1) 2} {key : Bits (n+1)}
    (arrived : LocalCycles.received ys = [key]) : observe (h ++ ys) = (observe h).push (key 0) := by
  rw [observe,observe,scan_value,scan_value,List.reverse_append,LocalCycles.received,List.filterMap_append,
    List.filterMap_reverse,←LocalCycles.received,arrived]
  rfl

def who (s : Seen) : {x // x ∈ people} :=
  ⟨next (s.count - 1) s.latest,everyone _⟩

def program (P : Suite) (n r d : Nat) (branch : Option Bool) : Program P (n+1) 2 where
  first := 0
  second := 1
  xs := [2]
  good := distinct
  wait := r
  rounds := d+6
  select h :=
    let s := scan h
    ⟨who s.value,s.steps+12⟩
  finish h :=
    let s := scan h
    ⟨vote branch s.value.first s.value.latest,s.steps+6⟩

def decideUser (h : Observe P (n+1) 2) := who (observe h)

def judge (branch : Option Bool) (h : Observe P (n+1) 2) :=
  vote branch (observe h).first (observe h).latest

def dispatch (P : Suite) (n r d : Nat) (branch : Option Bool) : Dispatch P (n+1) 2 :=
  ⟨fun _ ↦ ⟨program P n r d branch,12⟩⟩

theorem dispatch_player (P : Suite) (n r d : Nat) (branch : Option Bool) :
    (dispatch P n r d branch).player =
      adaptive 0 1 [2] r (d+6) decideUser (judge branch) := rfl

def budget (r d : Nat) : Nat := LocalCycles.cost 1 r (d+6)

def price (q : Nat) := 10*(q+2)+20

theorem fits (P : Suite) (n r d : Nat) (branch : Option Bool) :
    (dispatch P n r d branch).Fits (budget r d + 1) (price (budget r d)) := by
  intro y
  refine ⟨by simp only [dispatch,price]; omega,Nat.le_succ _,?_⟩
  intro h len
  have low := scan_cost h
  simp only [dispatch,program,price]
  constructor <;> omega

def route (v : Nat → Bool) (j : Nat) : Nat → List Member
  | 0 => []
  | d+1 => next j (v j) :: route v (j+1) d

theorem previous (v : Nat → Bool) (b : Bool) (i : Nat) (lt : i < j) (d : Nat) :
    route (Function.update v i b) j d = route v j d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [route,route,Function.update_of_ne lt.ne',ih (Nat.lt_succ_of_lt lt)]

theorem length_route (v : Nat → Bool) (j d : Nat) : (route v j d).length = d := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => rw [route,List.length_cons,ih]

theorem layout (v : Nat → Bool) (d : Nat) :
    route v 0 (d+6) =
      alternate (v 0) :: 0 :: alternate (v 2) :: 1 :: alternate (v 4) :: 2 :: route v 6 d := rfl

theorem contains (v : Nat → Bool) (d : Nat) (a : Member) : a ∈ route v 0 (d+6) := by
  have mem := everyone a
  rw [layout]
  simp only [people,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  tauto

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad
