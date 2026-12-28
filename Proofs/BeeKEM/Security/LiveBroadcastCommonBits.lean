module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonCompile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Machine

open Cost (Tick)

variable {R : Type} {n : Nat}

def lookup : List R → Nat → Tick (Option R)
  | [], _ => ⟨none, 1⟩
  | y :: _, 0 => ⟨some y, 2⟩
  | _ :: ys, i+1 =>
    let z := lookup ys i
    ⟨z.value, z.steps + 3⟩

theorem lookup_ok (ys : List R) (i : Nat) :
    (lookup ys i).value = ys[i]? ∧ (lookup ys i).steps ≤ 3 * ys.length + 2 := by
  induction ys generalizing i with
  | nil => simp [lookup]
  | cons y ys ih =>
    cases i with
    | zero => exact ⟨rfl, Nat.le_add_left _ _⟩
    | succ i =>
      refine ⟨(ih i).1, ?_⟩
      have := (ih i).2
      rw [lookup, List.length_cons]
      dsimp only
      omega

variable [DecidableEq U]

def locate (u : U) : List U → Tick Nat
  | [] => ⟨0,1⟩
  | x :: xs =>
    if u = x then ⟨0,3⟩ else
    let d := locate u xs
    ⟨d.value + 1, d.steps + 4⟩

theorem locate_ok (u : U) (xs : List U) :
    (locate u xs).value = xs.idxOf u ∧ (locate u xs).steps ≤ 4 * xs.length + 1 := by
  induction xs with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons a xs ih =>
    by_cases eq : u = a
    · subst a
      simp [locate]
      omega
    · rw [locate, ite_eq_right eq, List.idxOf_cons_ne _ (Ne.symm eq)]
      exact ⟨congrArg Nat.succ ih.1, by dsimp only; rw [List.length_cons]; omega⟩

variable (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (hs : List (Response U P (n+1)))

def readBit (u : U) : Tick Bool :=
  let us := a :: b :: xs
  let d := locate u us
  let j := (setup a b p watch xs).length + (2*d.value + 1) + 1
  let z := lookup hs j
  let bit := ((z.value.bind readResult).getD (fun _ ↦ false)) 0
  ⟨if d.value < us.length then bit else false, d.steps + z.steps + 10⟩

theorem readBit_value (u : U) :
    (readBit a b xs p watch hs u).value =
      independently a b xs (codes a b xs p watch hs) u := by
  simp only [readBit, independently, (locate_ok u (a :: b :: xs)).1, (lookup_ok hs _).1]
  split <;> rfl

def readPrice (more q : Nat) := 4*(more+2) + 3*(q+1) + 13

theorem readBit_steps (u : U) {q : Nat} (short : hs.length ≤ q+1) :
    (readBit a b xs p watch hs u).steps ≤ readPrice xs.length q := by
  have left := (locate_ok u (a :: b :: xs)).2
  have right := (lookup_ok hs ((setup a b p watch xs).length +
    (2 * (locate u (a :: b :: xs)).value + 1) + 1)).2
  rw [List.length_cons, List.length_cons] at left
  simp only [readBit, readPrice]
  omega

theorem read_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ readPrice (m z) (q z)) :=
  (((PolyBound.const 4).mul (pm.add (PolyBound.const 2))).add
    ((PolyBound.const 3).mul (pq.add (PolyBound.const 1)))).add (PolyBound.const 13)

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
