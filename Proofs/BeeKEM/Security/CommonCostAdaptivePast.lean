module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Past

open Cost (Tick)
open Cost.Path (gather gather_value gather_steps)

variable {P : Suite} {m q h : Nat} (hh : 0 < h)
    {w : Inputs P m q h} (R : Reader w) (a : User m) (j k : Nat)

def pairs (hh : 0 < h) (w : Inputs P m q h) (a : User m) (j k : Nat) : List (Batch.Pair P) :=
  ((List.ofFn fun i : Fin j ↦ (w (.epoch (Repeated.slot q (j+1-(i.val+1))))).1 ⟨0,hh⟩) ++
    (@List.cons (Batch.Pair P) (w (.localKey a)) [])).take k

def entry (i : Nat) : Tick (Batch.Pair P) :=
  if i < j then
    let y := R.get (.epoch (Repeated.slot q (j+1-(i+1))))
    ⟨y.value.1 ⟨0,hh⟩,y.steps+10⟩
  else
    let y := R.get (.localKey a)
    ⟨y.value,y.steps+3⟩

def recent : Tick (List (Batch.Pair P)) :=
  let xs := gather fun i : Fin (min k (j+1)) ↦ entry hh R a j i.val
  ⟨xs.value,xs.steps+3⟩

theorem recent_value : (recent hh R a j k).value = pairs hh w a j k := by
  simp only [recent,gather_value,pairs]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_take,List.length_append]
    rfl
  · intro i hi hj
    have bound : i < j + 1 := by
      rw [List.length_ofFn] at hi
      exact lt_of_lt_of_le hi (min_le_right _ _)
    rw [List.getElem_ofFn,List.getElem_take,entry]
    by_cases early : i < j
    · rw [ite_eq_left early,List.getElem_append_left (by simpa using early),
        List.getElem_ofFn]
      exact congrArg (fun y : Epoch P m q h ↦ y.1 ⟨0,hh⟩)
        (R.correct (.epoch (Repeated.slot q (j+1-(i+1)))))
    · have last : i = j := by omega
      rw [ite_eq_right early,List.getElem_append_right (by simpa using le_of_not_gt early)]
      have base := R.correct (.localKey a)
      refine base.trans ?_
      simp only [List.length_ofFn, last,Nat.sub_self]
      rfl

theorem length : (recent hh R a j k).value.length = min k (j+1) := by
  simp only [recent,gather_value,List.length_ofFn]

theorem entry_steps (i : Nat) (cheap : R.Within) :
    (entry hh R a j i).steps ≤ readCost h + 10 := by
  rw [entry]
  split
  · exact Nat.add_le_add_right (cheap _) 10
  · exact Nat.add_le_add (cheap _) (by decide : 3 ≤ 10)

def charge (h r : Nat) := r * (readCost h + 10 + 3) + 1 + 3

def price (h q : Nat) := charge h (q+2)

theorem exact_steps (cheap : R.Within) :
    (recent hh R a j k).steps ≤ charge h (min k (j+1)) :=
  Nat.add_le_add_right (gather_steps (fun i ↦ entry_steps hh R a j i.val cheap)) 3

theorem recent_steps (cheap : R.Within) (short : j ≤ q+1) :
    (recent hh R a j k).steps ≤ price h q := by
  apply (exact_steps hh R a j k cheap).trans
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ ((min_le_right k (j+1)).trans (Nat.succ_le_succ short))) 1) 3

theorem price_poly {h q : Nat → Nat} (ph : PolyBound h) (pq : PolyBound q) :
    PolyBound (fun z ↦ price (h z) (q z)) :=
  let each := ((read_poly ph).add (PolyBound.const 10)).add (PolyBound.const 3)
  (((pq.add (PolyBound.const 2)).mul each).add (PolyBound.const 1)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Past
