module

public import Proofs.BeeKEM.Security.PhaseCostCyclesActor
public import Proofs.BeeKEM.Security.PhaseRepeatedSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Cycles.Meter

open IdealSecret
open Cost (Tick)
open Wide.Select.Meter (Actor)

open Growing.All (People second guests)
open Wide.Select.Meter.Actor (Code)

def counter (r d : Nat) : Engine Nat (chain r d) where
  start := ⟨d,1⟩
  next
    | 0, v => ⟨.inl v,2⟩
    | j+1, v => ⟨.inr (if v then r+1 else r,j),6⟩
  view := chain r
  first := rfl
  proceeds j v := by cases j <;> rfl

theorem counter_within (r d : Nat) : (counter r d).Within 6 := by
  refine ⟨by exact (by decide : 1 ≤ 6),?_⟩
  intro s v
  cases s
  · exact (by decide : 2 ≤ 6)
  · exact le_rfl

def queries (l r d : Nat) : Tick Nat := ⟨prefixCost l + d*(r+4),15⟩

theorem queries_value (l r d : Nat) : (queries l r d).value = budget l (chain r d) :=
  (chain_budget l r d).symm

def shift {l : Nat} : List (Fin l) → Tick (List (Fin (l+1)))
  | [] => ⟨[],1⟩
  | i :: xs =>
    let a := shift xs
    ⟨i.succ :: a.value,a.steps+3⟩

theorem shift_value {l : Nat} (xs : List (Fin l)) :
    (shift xs).value = xs.map Fin.succ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [shift,ih,List.map_cons]

theorem shift_steps {l : Nat} (xs : List (Fin l)) : (shift xs).steps = 3*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [shift,ih,List.length_cons]
    omega

def people : (l : Nat) → Tick (List (Fin l))
  | 0 => ⟨[],1⟩
  | l+1 =>
    let a := people l
    let b := shift a.value
    ⟨0 :: b.value,a.steps+b.steps+3⟩

theorem people_value (l : Nat) : (people l).value = List.finRange l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [people,shift_value,ih,List.finRange_succ]

theorem people_steps (l : Nat) : (people l).steps ≤ 2*l*l+4*l+1 := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    simp only [people,shift_steps,people_value,List.length_finRange]
    nlinarith

def names (l : Nat) : Tick (List (People l)) :=
  let a := people l
  let b := shift a.value
  let c := shift b.value
  ⟨c.value,a.steps+b.steps+c.steps+3⟩

theorem names_value (l : Nat) : (names l).value = guests l := by
  simp only [names,shift_value,people_value,guests]

def nameCost (l : Nat) := 2*l*l+10*l+6

theorem names_steps (l : Nat) : (names l).steps ≤ nameCost l := by
  simp only [names,nameCost,shift_steps,shift_value,people_value,List.length_map,List.length_finRange]
  have bound := people_steps l
  omega

abbrev Memory (l : Nat) := Cursor (People l) Nat

def run (P : Suite) (n l r d : Nat) : Code P (l+1) (n+1) (Memory l) where
  boot _ :=
    let a := names l
    let t := beginWith (counter r d) 0 (second l) a.value
    ⟨t.value,a.steps+t.steps+(queries l r d).steps+3⟩
  move := move 0
  resume := resume (counter r d) 0

theorem same_compile {U R σ : Type} (A B : Actor U R σ)
    (moves : A.move = B.move) (steps : A.resume = B.resume) (q : Nat) (s : σ) :
    A.compile q s = B.compile q s := by
  induction q generalizing s with
  | zero => simp only [Actor.compile,moves]
  | succ q ih => simp only [Actor.compile,moves,steps,ih]

theorem run_value (P : Suite) (n l r d q : Nat) (enough : budget l (chain r d) ≤ q) :
    (run P n l r d).player q = All.stage l (chain r d) := by
  have ready : budget (guests l).length (chain r d) ≤ q := by
    rw [Growing.All.size]
    exact enough
  have eq := player (P := P) (n := n) (counter r d) 0 (second l) (guests l) ready
  refine Eq.trans ?_ eq
  funext y
  rw [Actor.player,Actor.player,same_compile (run P n l r d)
    (machine (counter r d) 0 (second l) (guests l)) rfl rfl]
  simp only [run,names_value,machine]

def work (l : Nat) := nameCost l + price l 6 + 15 + 3

theorem run_within (P : Suite) (n l r d q : Nat) :
    (run P n l r d).Within q (work l) := by
  have h := within (P := P) (n := n) (q := q) (counter r d) 0 (second l)
    (guests l) (counter_within r d)
  rw [Growing.All.size] at h
  apply Actor.within_of_steps
  · intro y
    simp only [run,names_value,work]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (names_steps l) (h.boot y)) 15) 3
  · intro s
    unfold work price
    cases s with
    | done => change 2 ≤ _; omega
    | run i x ys j t v =>
      cases i
      · change 3 ≤ _
        omega
      · change 4 ≤ _
        omega
  · intro s y
    exact (resume_steps (counter r d) 0 (counter_within r d) s y).trans
      (by unfold work price; omega)

theorem work_poly {l : Nat → Nat} (pl : PolyBound l) :
    PolyBound (fun z ↦ work (l z)) :=
  let a := ((((PolyBound.const 2).mul pl).mul pl).add
    ((PolyBound.const 10).mul pl)).add (PolyBound.const 6)
  ((a.add (price_poly pl (PolyBound.const 6))).add (PolyBound.const 15)).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Phase.Cycles.Meter
