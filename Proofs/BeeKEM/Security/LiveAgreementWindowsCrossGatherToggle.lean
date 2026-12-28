module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherReadout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

def toggle (t : Nat → Bits (n+1)) (i j : Nat) (b : Fin (n+1)) :=
  if j = i ∧ b = 0 then !t j b else t j b

def accumulated (t : Nat → Bits (n+1)) (d : Nat) (s : Bool) :=
  tally s (List.ofFn fun i : Fin d ↦ t i.val)

theorem tally_not (s : Bool) (ys : List (Bits (n+1))) :
    tally (!s) ys = !tally s ys := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    have swap : ((!s) ^^ y 0) = (!(s ^^ y 0)) := by cases s <;> cases y 0 <;> rfl
    change tally ((!s) ^^ y 0) ys = !tally (s ^^ y 0) ys
    rw [swap,ih]

theorem more (t : Nat → Bits (n+1)) (d : Nat) (s : Bool) :
    accumulated t (d+1) s = accumulated (fun j ↦ t (j+1)) d (s ^^ t 0 0) := by
  rw [accumulated,List.ofFn_succ]
  rfl

theorem toggled (t : Nat → Bits (n+1)) {d i : Nat} (lt : i < d) (s : Bool) :
    accumulated (toggle t i) d s = !accumulated t d s := by
  induction d generalizing i t s with
  | zero => omega
  | succ d ih =>
    rw [more,more]
    cases i with
    | zero =>
      have tail : (fun j ↦ toggle t 0 (j+1)) = fun j ↦ t (j+1) := by
        funext j b
        simp [toggle]
      have head : (s ^^ toggle t 0 0 0) = (!(s ^^ t 0 0)) := by
        simp only [toggle, and_self, ↓reduceIte]
        cases s <;> cases t 0 0 <;> rfl
      rw [tail,head]
      exact tally_not _ _
    | succ i =>
      have tail : (fun j ↦ toggle t (i+1) (j+1)) = toggle (fun j ↦ t (j+1)) i := by
        funext j b
        simp [toggle]
      have head : toggle t (i+1) 0 0 = t 0 0 := by simp [toggle]
      rw [tail,head]
      exact ih _ (Nat.lt_of_succ_lt_succ lt) _

variable (B : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k : Nat)
    (x : Ω) (t : Nat → Bits (n+1)) (r : Nat)

theorem ideal (good : (a :: xs).Nodup) :
    selected B f k (fun _ ↦ false) (x,t) a xs = accumulated t (xs.length+1) false := by
  obtain ⟨g,d,_,_,eq⟩ := readout (B.publicInputs x) k (Growing.output B f x) t
    (fun _ ↦ false) good
  rw [selected, replies,eq,accumulated,List.ofFn_succ_last]
  simp [readings,Growing.returned]

theorem changes (good : (a :: xs).Nodup) {i : Nat} (lt : i < xs.length+1) :
    let D := parity P n m
    let w := fun _ : Nat ↦ false
    let run := (B.derived f).game.run (play D a xs r) k w
    (run (x,toggle t i)).guess = (!(run (x,t)).guess) ∧
      turns D B f k w (x,toggle t i) a xs r ≠ turns D B f k w (x,t) a xs r := by
  dsimp only
  simp only [voted, vote_eq, turn_eq, ideal B f k x _ good, toggled t lt]
  cases accumulated t (xs.length+1) false <;> simp [rounds]

theorem attainable (good : (a :: xs).Nodup) (b : Bool) :
    ∃ y : Nat → Bits (n+1),
      let D := parity P n m
      let w := fun _ : Nat ↦ false
      ((B.derived f).game.run (play D a xs r) k w (x,y)).guess = b ∧
        turns D B f k w (x,y) a xs r = rounds r b := by
  let z : Nat → Bits (n+1) := fun _ _ ↦ false
  have choose : ∃ y : Nat → Bits (n+1), accumulated y (xs.length+1) false = b := by
    by_cases eq : accumulated z (xs.length+1) false = b
    · exact ⟨z,eq⟩
    refine ⟨toggle z 0,?_⟩
    rw [toggled z (Nat.succ_pos _)]
    cases a : accumulated z (xs.length+1) false <;> cases b <;> simp_all
  obtain ⟨y,eq⟩ := choose
  refine ⟨y,?_⟩
  simp only [voted,vote_eq,turn_eq,ideal B f k x _ good,eq,and_self]

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
