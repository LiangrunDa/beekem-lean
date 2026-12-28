module

public import Proofs.BeeKEM.Security.PhaseCostManyLow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value someOf someOf_steps)
open Wide.Select.Meter (first first_value first_steps)
open Two.Meter (Matrix read graph graph_value graph_steps fill fill_value fill_steps fillCost fill_poly)

variable {n d i w p : Nat} (G : Matrix n)

def locate (s : Vertices n) (d : Nat) : Tick (Option (Fin n)) :=
  first (fun a ↦
    let xs := near G s a
    ⟨decide (d ≤ xs.value.length),xs.steps+2*xs.value.length+3⟩) s

theorem locate_value (s : Vertices n) (d : Nat) :
    (locate G s d).value = center (read G) s d := by
  simp only [locate,first_value,near_value,center]

def locateCost (n : Nat) := scanBound n (scanBound n 5+2*n+3)

theorem locate_steps {s : Vertices n} (len : s.length ≤ n) (d : Nat) :
    (locate G s d).steps ≤ locateCost n := by
  apply first_steps len
  intro a _
  exact Nat.add_le_add_right
    (Nat.add_le_add (near_steps G len a) (Nat.mul_le_mul_left 2 (near_small G len a))) 3

def takeBlock (s : Vertices n) (d : Nat) (a : Fin n) : Tick (Vertices n) :=
  let xs := near G s a
  ⟨xs.value.take d,xs.steps+6*xs.value.length+3⟩

theorem take_value (s : Vertices n) (d : Nat) (a : Fin n) :
    (takeBlock G s d a).value = block (read G) s d a := by
  simp only [takeBlock,near_value,block]

theorem take_small {s : Vertices n} (len : s.length ≤ n) (d : Nat) (a : Fin n) :
    (takeBlock G s d a).value.length ≤ n := by
  rw [take_value]
  exact (block_sub ..).length_le.trans len

def takeCost (n : Nat) := scanBound n 5+6*n+3

theorem take_steps {s : Vertices n} (len : s.length ≤ n) (d : Nat) (a : Fin n) :
    (takeBlock G s d a).steps ≤ takeCost n :=
  Nat.add_le_add_right
    (Nat.add_le_add (near_steps G len a) (Nat.mul_le_mul_left 6 (near_small G len a))) 3

def remainder (s g : Vertices n) : Tick (Vertices n) :=
  collect (fun x ↦
    let inside := member g x
    ⟨if !inside.value then some x else none,inside.steps+3⟩) s

theorem remainder_value (s g : Vertices n) : (remainder s g).value = others s g := by
  simp only [remainder,collect_value,member_value,others]
  exact congrFun (List.filterMap_eq_filter (p := fun x ↦ !g.contains x)) _

theorem remainder_small {s : Vertices n} (len : s.length ≤ n) (g : Vertices n) :
    (remainder s g).value.length ≤ n :=
  (Cost.collect_length _ _).trans len

def remainderCost (n : Nat) := scanBound n (scanBound n 2+3)

theorem remainder_steps {s g : Vertices n} (len : s.length ≤ n) (small : g.length ≤ n) :
    (remainder s g).steps ≤ remainderCost n := by
  apply collect_steps len
  exact fun x _ ↦ Nat.add_le_add_right (member_steps small x) 3

def combine (i d : Nat) (g : Vertices n) (c : Paint n w) (t : Paint n (i*w+d)) :
    Tick (Paint n ((i+1)*w+d)) :=
  fill fun x ↦
    let inside := member g x
    ⟨Fin.cast (slots i w d) (if inside.value then Fin.castAdd (i*w+d) (atVertex c x)
      else Fin.natAdd w (atVertex t x)),inside.steps+7⟩

theorem combine_value (i d : Nat) (g : Vertices n) (c : Paint n w) (t : Paint n (i*w+d)) :
    (combine i d g c t).value = join i d g c t := by
  simp only [combine,fill_value,member_value,List.contains_iff_mem,join]

def combineCost (n : Nat) := fillCost n (scanBound n 2+7)

theorem combine_steps (i d : Nat) {g : Vertices n} (small : g.length ≤ n)
    (c : Paint n w) (t : Paint n (i*w+d)) :
    (combine i d g c t).steps ≤ combineCost n := by
  apply fill_steps
  exact fun x ↦ Nat.add_le_add_right (member_steps small x) 7

def finish (i w : Nat) (pos : 0 < d) (s : Vertices n) : Tick (Paint n (i*w+d)) :=
  let base := low G pos s
  let out := fill fun x ↦ ⟨Fin.natAdd (i*w) (atVertex base.value x),5⟩
  ⟨out.value,base.steps+out.steps+3⟩

theorem finish_value (i w : Nat) (pos : 0 < d) (s : Vertices n) :
    (finish G i w pos s).value = liftLow i w (greedy pos (read G) s) := by
  simp only [finish,fill_value,low_value,liftLow]

def finishCost (n d : Nat) := lowCost n d + fillCost n 5 + 3

theorem finish_steps (i w : Nat) (pos : 0 < d) {s : Vertices n} (len : s.length ≤ n) :
    (finish G i w pos s).steps ≤ finishCost n d := by
  apply Nat.add_le_add_right _ 3
  apply Nat.add_le_add (low_steps G pos len)
  exact fill_steps fun _ ↦ le_rfl

def splitCost (n p : Nat) :=
  locateCost n + takeCost n + remainderCost n + p + combineCost n + 10

theorem split_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ splitCost (n z) (p z)) :=
  let two := PolyBound.const 2
  let three := PolyBound.const 3
  let near := scan_poly pn (PolyBound.const 5)
  let locate := scan_poly pn ((near.add (two.mul pn)).add three)
  let take := (near.add ((PolyBound.const 6).mul pn)).add three
  let remain := scan_poly pn ((scan_poly pn two).add three)
  let merge := fill_poly pn ((scan_poly pn two).add (PolyBound.const 7))
  ((((locate.add take).add remain).add pp).add merge).add (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter
