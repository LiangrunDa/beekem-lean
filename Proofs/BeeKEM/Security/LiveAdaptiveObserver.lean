module

public import Proofs.BeeKEM.Security.LiveAdaptiveChain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat}

def Status.afterRound (us : List U) (qs : List (Query U)) : Status U :=
  ⟨fun x ↦ x ∈ us, fun x ↦ ∃ u c i j, Query.challenge u c i ∈ qs ∧
    Query.update x j ∈ qs ∧ i < j⟩

def inspect (read : Choice U P n) (c : U → Nat) (e : Nat) (before : List (Response U P n)) :
    List U → List (Response U P n) → List (Query U)
  | [], _ => []
  | u :: us, ack :: key :: rest =>
    let ask := read u (c u) (before ++ [ack])
    let q := if ask then Query.challenge u (c u) e else .reveal u (c u)
    .update u e :: q :: inspect read c (e+1) (before ++ [ack,key]) us rest
  | _, _ => []

variable [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Rules U P n)

def status (hs : List (Response U P n)) : Status U :=
  let m := (setup a b p watch xs).length + 1
  let us := a :: b :: xs
  let e := target p xs.length
  let asked := inspect s.read (counter a e) e (hs.take m) us (hs.drop m)
  Status.afterRound us (Individual.head a b xs p watch asked)

def Observable : Prop :=
  ∀ hs, Follows (status a b xs p watch s hs) (s.tail hs)

def Uniform (us : List U) (tail : Wave.Tail U P n) : Prop :=
  ∀ v : Status U, (∀ u ∈ us, v.eligible u) → ∀ hs, Follows v (tail hs)

omit [DecidableEq U] in
theorem Uniform.policy {us : List U} {tail : Wave.Tail U P n} (ok : Uniform us tail) :
    Policy us tail :=
  ok (Status.start us) (fun _ mem ↦ mem)

theorem Uniform.observable (ok : Uniform (a :: b :: xs) s.tail) :
    Observable a b xs p watch s :=
  fun hs ↦ ok (status a b xs p watch s hs) (fun _ mem ↦ mem) hs

variable (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool)

theorem response_length (st : Public.State U P) (j : Nat) (rs : List (Request U)) :
    (responses I k out t w st j rs).length = rs.length := by
  induction rs generalizing st j with
  | nil => rfl
  | cons r rs ih =>
    rw [responses, List.length_cons, List.length_cons, ih]

theorem inspect_window (c : U → Nat) (tree : Tree U P) (g : Public.Group U P)
    (e j : Nat) (before extra : List (Response U P n)) (us : List U) :
    let pair := window I out t w (fun _ ↦ false) s.read c tree g e j before us
    inspect s.read c e before us (pair.2 ++ extra) = pair.1 := by
  induction us generalizing e j g before with
  | nil => cases extra with
    | nil => rfl
    | cons _ tail => cases tail <;> rfl
  | cons x us ih =>
    simp only [window, List.cons_append, inspect, Bool.false_or]
    exact congrArg (List.cons _) (congrArg (List.cons _) (ih _ _ _ _))

theorem status_eq (g : Public.Group U P) :
    let before := start I k out t w a b xs p watch
    let us := a :: b :: xs
    let e := target p xs.length
    let pair := round I k out t w (fun _ ↦ false) s.read a b xs p watch g
    let hs := before ++ pair.2 ++ receipts us (us.zipIdx e)
    status a b xs p watch s hs =
      Status.afterRound us (Individual.head a b xs p watch pair.1) := by
  intro first us e pair hs
  have length : first.length = (setup a b p watch xs).length + 1 := by
    unfold first start
    rw [List.length_cons, response_length]
  unfold status hs
  dsimp only
  rw [List.append_assoc, ← length, List.take_left, List.drop_left]
  exact congrArg (fun rs ↦ Status.afterRound us (Individual.head a b xs p watch rs))
    (inspect_window s I out t w (counter a e) (g.net.materialize g.seen) g e 0 first _ us)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
