module

public import Proofs.BeeKEM.Security.PhaseLearningMany
public import Proofs.BeeKEM.Security.PhaseCostTwo
public import Proofs.BeeKEM.Security.SelectCostLookup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value someOf someOf_steps)
open Wide.Select.Meter (first first_value first_steps)
open Two.Meter (Matrix read graph graph_value graph_steps fill fill_value fill_steps fillCost fill_poly)

variable {n d i w p : Nat} (G : Matrix n)

def member (s : Vertices n) (x : Fin n) : Tick Bool :=
  someOf s fun y ↦ ⟨x == y,2⟩

theorem member_value (s : Vertices n) (x : Fin n) :
    (member s x).value = s.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp [member]

theorem member_steps {s : Vertices n} (len : s.length ≤ i) (x : Fin n) :
    (member s x).steps ≤ scanBound i 2 :=
  someOf_steps len fun _ _ ↦ le_rfl

def near (s : Vertices n) (a : Fin n) : Tick (Vertices n) :=
  collect (fun b ↦ ⟨Option.guard (read G a) b,5⟩) s

theorem near_value (s : Vertices n) (a : Fin n) :
    (near G s a).value = neighbors (read G) s a := by
  simp only [near,collect_value,neighbors,List.filterMap_eq_filter]

theorem near_steps {s : Vertices n} (len : s.length ≤ n) (a : Fin n) :
    (near G s a).steps ≤ scanBound n 5 :=
  collect_steps len fun _ _ ↦ le_rfl

theorem near_small {s : Vertices n} (len : s.length ≤ n) (a : Fin n) :
    (near G s a).value.length ≤ n := (Cost.collect_length _ _).trans len

def avoid (pos : 0 < d) (bad : List (Fin d)) : Tick (Fin d) :=
  let choice := first (fun i ↦ (member bad i).map not) (List.finRange d)
  ⟨choice.value.getD ⟨0,pos⟩,choice.steps+3*d+3⟩

theorem avoid_value (pos : 0 < d) (bad : List (Fin d)) :
    (avoid pos bad).value = unused pos bad := by
  simp only [avoid,first_value,Tick.map,member_value,unused]

def avoidCost (n d : Nat) := scanBound d (scanBound n 2+1)+3*d+3

theorem avoid_steps (pos : 0 < d) {bad : List (Fin d)} (len : bad.length ≤ n) :
    (avoid pos bad).steps ≤ avoidCost n d := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add_right _ (3*d)
  exact first_steps List.length_finRange.le fun i _ ↦ Nat.add_le_add_right (member_steps len i) 1

def blocked (s : Vertices n) (a : Fin n) (c : Paint n d) : Tick (List (Fin d)) :=
  let xs := near G s a
  let colors := collect (fun x ↦ ⟨some (atVertex c x),3⟩) xs.value
  ⟨colors.value,xs.steps+colors.steps+2⟩

theorem blocked_value (s : Vertices n) (a : Fin n) (c : Paint n d) :
    (blocked G s a c).value = (neighbors (read G) s a).map (atVertex c) := by
  simp only [blocked,near_value,collect_value]
  exact congrFun (List.filterMap_eq_map (f := atVertex c)) _

def blockCost (n : Nat) := scanBound n 5+scanBound n 3+2

theorem blocked_steps {s : Vertices n} (len : s.length ≤ n) (a : Fin n) (c : Paint n d) :
    (blocked G s a c).steps ≤ blockCost n := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add (near_steps G len a)
  apply collect_steps (near_small G len a)
  exact fun _ _ ↦ le_rfl

def low (pos : 0 < d) : Vertices n → Tick (Paint n d)
  | [] => fill fun _ ↦ ⟨⟨0,pos⟩,2⟩
  | a :: s =>
    let prev := low pos s
    let bad := blocked G s a prev.value
    let color := avoid pos bad.value
    let out := fill fun b ↦ ⟨if b = a then color.value else atVertex prev.value b,4⟩
    ⟨out.value,prev.steps+(bad.steps+color.steps+out.steps+5)⟩

theorem low_value (pos : 0 < d) (s : Vertices n) :
    (low G pos s).value = greedy pos (read G) s := by
  induction s with
  | nil => simp only [low,fill_value,greedy]
  | cons a s ih => simp only [low,fill_value,ih,avoid_value,blocked_value,greedy,update]

def lowUnit (n d : Nat) := blockCost n+avoidCost n d+fillCost n 4+5

def lowCost (n d : Nat) := fillCost n 2+n*lowUnit n d

theorem low_by_length (pos : 0 < d) {s : Vertices n} (len : s.length ≤ n) :
    (low G pos s).steps ≤ fillCost n 2+s.length*lowUnit n d := by
  induction s with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact fill_steps fun _ ↦ le_rfl
  | cons a s ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    have lt : s.length ≤ n := by simpa using (Nat.le_of_succ_le len)
    apply Nat.add_le_add (ih lt)
    apply Nat.add_le_add_right _ 5
    apply Nat.add_le_add
    case h₂ => exact fill_steps fun _ ↦ le_rfl
    apply Nat.add_le_add (blocked_steps G lt a _)
    apply avoid_steps
    rw [blocked_value,List.length_map]
    exact (List.length_filter_le _ _).trans lt

theorem low_steps (pos : 0 < d) {s : Vertices n} (len : s.length ≤ n) :
    (low G pos s).steps ≤ lowCost n d :=
  (low_by_length G pos len).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)

theorem low_poly {n d : Nat → Nat} (pn : PolyBound n) (pd : PolyBound d) :
    PolyBound (fun z ↦ lowCost (n z) (d z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let five := PolyBound.const 5
  let blocked := ((scan_poly pn five).add (scan_poly pn three)).add two
  let choice := ((scan_poly pd ((scan_poly pn two).add one)).add (three.mul pd)).add three
  let step := ((blocked.add choice).add (fill_poly pn (PolyBound.const 4))).add five
  (fill_poly pn two).add (pn.mul step)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter
