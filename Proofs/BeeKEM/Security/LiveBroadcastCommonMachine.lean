module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonActors

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Machine

open Cost (Tick)

structure State (U R : Type) where
  early : Bool
  pending : List (Request U)
  seen : List R

variable {R : Type}

structure Routine (U R : Type) where
  front : List (Request U)
  extend : List R → Tick (List (Request U))
  test : List R → Tick Bool

variable (C : Routine U R)

def enter (early : Bool) (pending : List (Request U)) (seen : List R) : Tick (State U R) :=
  if early && pending.isEmpty then
    let next := C.extend seen
    ⟨⟨false, next.value, seen⟩, next.steps + 4⟩
  else ⟨⟨early, pending, seen⟩, 4⟩

def code : Meter.Actor U R (State U R) where
  boot y :=
    let next := enter C true C.front [y]
    ⟨next.value, C.front.length + next.steps + 2⟩
  move s := match s.pending with
    | [] =>
      let result := C.test s.seen
      ⟨.inl result.value, result.steps + 3⟩
    | req :: _ => ⟨.inr req, 3⟩
  resume s y :=
    let next := enter C s.early s.pending.tail (s.seen ++ [y])
    ⟨next.value, s.seen.length + next.steps + 4⟩

theorem enter_seen (early : Bool) (pending : List (Request U)) (seen : List R) :
    (enter C early pending seen).value.seen = seen := by
  unfold enter
  split <;> rfl

theorem seen_length {d : Nat} {s : State U R} (reached : (code C).Reached d s) :
    s.seen.length = d + 1 := by
  induction reached with
  | start => rw [code, enter_seen]; rfl
  | after _ _ _ ih =>
    simp only [code, enter_seen, List.length_append, List.length_singleton, ih]

structure Limit (q u : Nat) : Prop where
  front : C.front.length ≤ q
  extend : ∀ hs, hs.length ≤ q+1 → (C.extend hs).steps ≤ u
  test : ∀ hs, hs.length ≤ q+1 → (C.test hs).steps ≤ u

def price (q u : Nat) := q + u + 10

theorem within {q u : Nat} (ok : Limit C q u) : (code C).Within q (price q u) := by
  have bound (b rs hs) (le : hs.length ≤ q+1) : (enter C b rs hs).steps ≤ u+4 := by
    have := ok.extend hs le
    unfold enter
    split <;> dsimp only <;> omega
  constructor
  · intro y
    have short := ok.front
    have small := bound true C.front [y] (Nat.succ_le_succ (Nat.zero_le _))
    simp only [code, price]
    omega
  · intro d s reached le
    have cost := ok.test s.seen ((seen_length C reached).trans_le (Nat.succ_le_succ le))
    simp only [code, price]
    split <;> dsimp only <;> omega
  · intro d s req reached le _ y
    have len := seen_length C reached
    have small := bound s.early s.pending.tail (s.seen ++ [y])
      (by rw [List.length_append, List.length_singleton, len]; omega)
    simp only [code, price]
    omega

theorem price_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (q z) (u z)) := (pq.add pu).add (PolyBound.const 10)

variable {n : Nat} (B : Routine U (Response U P n))

def finish : Wave.Tail U P n :=
  fun hs ↦ perform (fun ys ↦ .stop (B.test ys).value) (B.extend hs).value hs

theorem compiled_end {q : Nat} (rs : List (Request U)) (hs : List (Response U P n))
    (room : rs.length ≤ q) :
    (code B).compile q ⟨false,rs,hs⟩ = perform (fun ys ↦ .stop (B.test ys).value) rs hs := by
  induction rs generalizing q hs with
  | nil => cases q <;> rfl
  | cons req rs ih =>
    cases q with
    | zero => simp at room
    | succ q =>
      exact congrArg (Strategy.ask req) (funext fun y ↦ ih (hs ++ [y])
        (Nat.le_of_succ_le_succ room))

theorem compiled_front {q cap : Nat} (rs : List (Request U)) (hs : List (Response U P n))
    (late : ∀ ys, (B.extend ys).value.length ≤ cap) (room : rs.length + cap ≤ q) :
    (code B).compile q (enter B true rs hs).value = perform (finish B) rs hs := by
  induction rs generalizing q hs with
  | nil =>
    rw [List.length_nil, Nat.zero_add] at room
    exact compiled_end B _ _ ((late hs).trans room)
  | cons req rs ih =>
    rw [List.length_cons] at room
    cases q with
    | zero => omega
    | succ q =>
      exact congrArg (Strategy.ask req) (funext fun y ↦ ih (hs ++ [y]) (by omega))

theorem compiled {q cap : Nat} (late : ∀ ys, (B.extend ys).value.length ≤ cap)
    (room : B.front.length + cap ≤ q) :
    (code B).player q = fun hello ↦ perform (finish B) B.front [hello] :=
  funext fun _ ↦ compiled_front B _ _ late room

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
