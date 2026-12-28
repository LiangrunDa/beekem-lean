module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingTriadSecure
public import Proofs.BeeKEM.Security.PhaseCostPruneUnaryMain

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

def rounds (m d : Nat) := 2*(m+2)+d

def after (a : People m) : People m :=
  if h : a.val+1 < m+2 then ⟨a.val+1,h⟩ else 0

theorem moves (a : People m) : after a ≠ a := by
  unfold after
  split <;> intro eq <;> have h := congrArg Fin.val eq <;> simp only [Fin.val_zero] at h <;> omega

def tick (m : Nat) : Nat → Tick (People m × Bool)
  | 0 => ⟨(0,true),3⟩
  | j+1 =>
    let c := tick m j
    let y := if c.value.2 then (c.value.1,false) else (after c.value.1,true)
    ⟨y,c.steps+8⟩

theorem tick_price (m j : Nat) : (tick m j).steps = 8*j+3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [tick,ih]
    omega

theorem tick_pair (m j : Nat) :
    (tick m (j+2)).value = (after (tick m j).value.1,(tick m j).value.2) := by
  simp only [tick]
  by_cases h : (tick m j).value.2 = true <;> simp [h]

theorem even (m : Nat) {i : Nat} (room : i < m+2) :
    (tick m (2*i)).value = (⟨i,room⟩,true) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,tick_pair,ih (Nat.lt_of_succ_lt room)]
    simp [after,room]

def select (j : Nat) (b : Bool) : People m :=
  let t := (tick m j).value
  if t.2 && b then after t.1 else t.1

def side (a : People m) (b : Bool) := if b then after a else a

theorem adaptive (a : People m) (b : Bool) : select (2*a.val) b = side a b := by
  simp [select,even m a.isLt,side]

theorem anchor (a : People m) (b : Bool) : select (2*a.val+1) b = a := by
  simp [select,tick,even m a.isLt]

theorem side_injective (a : People m) : Function.Injective (side a) := by
  intro b c eq
  cases b <;> cases c <;> simp [side,moves,(moves a).symm] at eq ⊢

def route (m : Nat) (v : Nat → Bool) (j d : Nat) : List (People m) :=
  List.ofFn fun i : Fin d ↦ select (j+i.val) (v (j+i.val))

theorem route_cons (v : Nat → Bool) (j d : Nat) :
    route m v j (d+1) = select j (v j) :: route m v (j+1) d := by
  simp only [route,List.ofFn_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero]
  simp only [Nat.add_left_comm 1,Nat.add_assoc,Nat.add_comm _ 1]

theorem length_route (v : Nat → Bool) (j d : Nat) : (route m v j d).length = d :=
  List.length_ofFn

theorem position (v : Nat → Bool) (a : People m) (d : Nat) :
    (route m v 0 (rounds m d))[2*a.val]? = some (side a (v (2*a.val))) := by
  have room : 2*a.val < rounds m d := by unfold rounds; have := a.isLt; omega
  simp [route,room,adaptive]

theorem contains (v : Nat → Bool) (a : People m) (d : Nat) :
    a ∈ route m v 0 (rounds m d) := by
  have room : 2*a.val+1 < rounds m d := by unfold rounds; have := a.isLt; omega
  exact List.mem_ofFn.mpr ⟨⟨2*a.val+1,room⟩,by simp [anchor]⟩

abbrev Mark (m : Nat) := Option (People m × Bool)

def vote (branch : Mark m) (v : Nat → Bool) (t : Nat) : Bool :=
  match branch with
  | none => v t
  | some (a,b) => (v (2*a.val) == b) && v t

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
