module

public import Proofs.BeeKEM.Security.CommonPackFeatureRenew

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

open Cost (Tick)

variable {α : Type} {m q : Nat}

def splitLast : List α → Tick (List α × Option α)
  | [] => ⟨([],none),2⟩
  | [a] => ⟨([],some a),4⟩
  | a::b::xs =>
    let tail := splitLast (b::xs)
    ⟨(a::tail.value.1,tail.value.2),tail.steps+5⟩

theorem splitLast_value (xs : List α) :
    (splitLast xs).value = (xs.dropLast,xs.getLast?) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simp [splitLast,ih]

theorem splitLast_steps (xs : List α) : (splitLast xs).steps ≤ 5*xs.length+2 := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact (show 4 ≤ 7 from by decide)
    | cons b xs =>
      rw [splitLast,List.length_cons]
      exact (Nat.add_le_add_right ih 5).trans (by omega)

def author (m q : Nat) : Feature m q (m+2) where
  get _ xs := match xs.getLast? with
    | some (.update x _) => x.succ
    | _ => 0

theorem author_update {s : Slot q} {xs : List (Query (User m))} (x : User m)
    (serial : Serial 1 xs) (up : Query.update x (s.val+1) ∈ xs) :
    (author m q).get s (throughRow s xs) = x.succ := by
  simp [author,(serial.last_update x).mpr up]

def authorProgram (m q : Nat) : Program (author m q) where
  run _ xs :=
    let tail := splitLast xs
    ⟨match tail.value.2 with
     | some (.update x _) => x.succ
     | _ => 0,tail.steps+5⟩
  value _ xs := by simp only [splitLast_value,author]

theorem author_within (m q : Nat) : (authorProgram m q).Within (5*(q+1)+7) := by
  intro _ xs len _
  change (splitLast xs).steps + 5 ≤ _
  have := splitLast_steps xs
  omega

namespace Recovery

def count (x : User m) (state : Option Nat) : List (Query (User m)) → Tick (Option Nat)
  | [] => ⟨state,1⟩
  | r::xs =>
    let z := count x (advance x state r) xs
    ⟨z.value,z.steps+10⟩

theorem count_value (x : User m) (state : Option Nat) (xs : List (Query (User m))) :
    (count x state xs).value = xs.foldl (advance x) state := by
  induction xs generalizing state with
  | nil => rfl
  | cons r xs ih => exact ih _

theorem count_steps (x : User m) (state : Option Nat) (xs : List (Query (User m))) :
    (count x state xs).steps = 10*xs.length+1 := by
  induction xs generalizing state with
  | nil => rfl
  | cons r xs ih =>
    simp only [count,List.length_cons,ih]
    omega

def evaluate (q : Nat) (xs : List (Query (User m))) : Tick (Fin (width m q)) :=
  let tail := splitLast xs
  match tail.value.2 with
  | some (.update x _) =>
    let z := count x none tail.value.1
    let c : Fin (q+2) := match z.value with
      | none => 0
      | some j => ⟨min j q + 1,by omega⟩
    ⟨(finProdFinEquiv (x,c)).succ,tail.steps+z.steps+14⟩
  | _ => ⟨0,tail.steps+5⟩

def program (m q : Nat) : Program (feature m q) where
  run _ := evaluate q
  value _ xs := by
    simp only [evaluate,splitLast_value,count_value,feature,encode,counter,since]
    cases xs.getLast? with
    | none => rfl
    | some r => cases r <;> rfl

def price (q : Nat) := 15*(q+1)+17

theorem within (m q : Nat) : (program m q).Within (price q) := by
  intro s xs len _
  have := splitLast_steps xs
  change (evaluate q xs).steps ≤ price q
  simp only [evaluate,splitLast_value,price]
  split
  · simp only [count_steps,List.length_dropLast]
    omega
  exact (Nat.add_le_add_right this 5).trans (by omega)

theorem price_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ price (q z)) :=
  ((PolyBound.const 15).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 17)

end Recovery
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
