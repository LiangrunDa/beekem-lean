module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredBlend

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Blend.Meter

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Cost (Tick)
open Peel.Meter (Step Program Software Fast)

section One

variable {m q W n p r : Nat} {F : Feature m q W} {D E : Peel.Action m}

def tally (a x : Peel.Active n) : List (Fin n) → Tick Nat
  | [] => ⟨0,1⟩
  | i::is =>
    let rest := tally a x is
    ⟨Peel.bit (a i && x i) + rest.value,rest.steps+7⟩

theorem tally_value (a x : Peel.Active n) (xs : List (Fin n)) :
    (tally a x xs).value = (xs.map fun i ↦ Peel.bit (a i && x i)).sum := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [tally,List.map_cons,List.sum_cons,← ih]

theorem tally_steps (a x : Peel.Active n) (xs : List (Fin n)) :
    (tally a x xs).steps = 1+7*xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih => rw [tally,List.length_cons,Nat.mul_succ,← Nat.add_assoc,← ih]

def score (a x : Peel.Active n) : Tick Nat :=
  let t := tally a x (List.finRange n)
  ⟨t.value,t.steps+4*n+2⟩

theorem score_value (a x : Peel.Active n) : (score a x).value = Blend.count a x := by
  simp only [score,tally_value,← List.ofFn_eq_map,List.sum_ofFn,Blend.count,Peel.size]

def compare (D E : Step n) : Step n := fun a ↦
  let x := D a
  let y := E a
  let l := score a x.value
  let r := score a y.value
  ⟨if l.value ≤ r.value then y.value else x.value,x.steps+y.steps+l.steps+r.steps+5⟩

theorem compare_value (D E : Step n) (a : Peel.Active n) :
    (compare D E a).value = pick a (D a).value (E a).value := by
  simp only [compare,score_value,pick]

def scoreCost (n : Nat) := 1+7*n+4*n+2

def price (n p r : Nat) := p+r+scoreCost n+scoreCost n+5

theorem compare_steps {D E : Step n} {a : Peel.Active n}
    (left : (D a).steps ≤ p) (right : (E a).steps ≤ r) :
    (compare D E a).steps ≤ price n p r := by
  simp only [compare,score,tally_steps,List.length_finRange]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add left right) _) _) _

variable (U : Program F D) (V : Program F E)

def program : Program F (mix D E) where
  field := U.field
  prepare n Y :=
    let left := U.prepare n Y
    let right := V.prepare n Y
    ⟨compare left.value right.value,left.steps+right.steps+3⟩
  correct n Y a := by simp only [compare_value,U.correct,V.correct,mix]

theorem within (left : U.Within n p) (right : V.Within n r) :
    (program U V).Within n (price n p r) := by
  refine ⟨fun i xs l v ↦ (left.field i xs l v).trans ?_,?_,?_⟩
  · unfold price
    omega
  · intro Y len
    exact (Nat.add_le_add_right (Nat.add_le_add (left.init Y len) (right.init Y len)) 3).trans
      (by unfold price; omega)
  intro Y len a
  exact compare_steps (left.step Y len a) (right.step Y len a)

end One

theorem price_poly {n p r : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) (pr : PolyBound r) :
    PolyBound (fun z ↦ price (n z) (p z) (r z)) :=
  let each := (((PolyBound.const 1).add ((PolyBound.const 7).mul pn)).add
    ((PolyBound.const 4).mul pn)).add (PolyBound.const 2)
  (((pp.add pr).add each).add each).add (PolyBound.const 5)

variable {bits m q N W : Nat → Nat} {F : Fields bits m q N W}
    {D E : Peel.Actions bits m q N}

def actions (D E : Peel.Actions bits m q N) : Peel.Actions bits m q N :=
  fun z k u ↦ mix (D z k u) (E z k u)

def software (U : Software F D) (V : Software F E) : Software F (actions D E) :=
  fun z k u ↦
    let a := U z k u
    let b := V z k u
    ⟨program a.value b.value,a.steps+b.steps+3⟩

theorem fast {U : Software F D} {V : Software F E} (left : Fast U) (right : Fast V) :
    Fast (software U V) := by
  intro n pn
  obtain ⟨p,pp,l⟩ := left n pn
  obtain ⟨r,pr,h⟩ := right n pn
  refine ⟨_,price_poly pn pp pr,?_⟩
  intro z k hk u
  obtain ⟨a,b⟩ := l z k hk u
  obtain ⟨x,y⟩ := h z k hk u
  exact ⟨(Nat.add_le_add_right (Nat.add_le_add a x) 3).trans (by unfold price; omega),
    within _ _ b y⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Blend.Meter
