module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive
namespace Machine

variable {n r : Nat} [DecidableEq U] {a b : U} {xs : List U} {p : Nat} {watch : Watch}
    {pick : List (Response U P n) → Individual.Plan U r} {judge : Round.Judge U P n}
    {C : Routine U (Response U P n)}

omit [DecidableEq U] in
theorem execute_all (tail : Wave.Tail U P n) (rs : List (Request U)) (hs : List (Response U P n)) :
    execute (fun _ ↦ false) (fun _ _ _ ↦ true) tail rs hs = perform tail rs hs := by
  induction rs generalizing hs with
  | nil => rfl
  | cons req rs ih =>
    have same : choose (fun _ ↦ false) (fun _ _ _ ↦ true) hs req = req := by cases req <;> rfl
    simp only [perform, Adaptive.execute, same]
    exact congrArg (Strategy.ask req) (funext fun _ ↦ ih _)

structure Implements (C : Routine U (Response U P n)) (a b : U) (xs : List U)
    (p : Nat) (watch : Watch) (pick : List (Response U P n) → Individual.Plan U r)
    (judge : Round.Judge U P n) : Prop where
  front : C.front = Adaptive.initial a b xs p watch
  extend : ∀ hs, (C.extend hs).value = Individual.finish (a :: b :: xs) (pick hs)
  test : ∀ hs, (C.test hs).value = judge hs

variable (ok : Implements C a b xs p watch pick judge)

include ok

theorem Implements.length :
    C.front.length + (remaining (a :: b :: xs) (Fin.last r)).length ≤
      Broadcast.capacity xs.length p r + 1 := by
  rw [ok.front, ← List.length_append, Adaptive.split]
  exact Broadcast.length a b xs p r watch

theorem Implements.finish :
    Machine.finish C = after pick (Individual.finish (a :: b :: xs)) judge := by
  funext hs
  have test : (fun ys ↦ (C.test ys).value) = judge := funext ok.test
  unfold Machine.finish after
  rw [ok.extend]
  exact congrArg (fun f ↦ perform (fun h ↦ .stop (f h))
    (Individual.finish (a :: b :: xs) (pick hs)) hs) test

theorem Implements.player {q : Nat} (room : Broadcast.capacity xs.length p r + 1 ≤ q) :
    (code C).player q = group a b xs p watch pick judge := by
  have late (hs) : (C.extend hs).value.length ≤
      (remaining (a :: b :: xs) (Fin.last r)).length := by
    rw [ok.extend]
    exact Individual.finish_length _ _
  rw [compiled C late (ok.length.trans room)]
  funext y
  unfold group Individual.player rules
  dsimp only
  rw [execute_all, ok.finish, ok.front]

theorem Implements.within {q u : Nat} (room : Broadcast.capacity xs.length p r + 1 ≤ q)
    (build : ∀ hs, hs.length ≤ q+1 → (C.extend hs).steps ≤ u)
    (decision : ∀ hs, hs.length ≤ q+1 → (C.test hs).steps ≤ u) :
    (code C).Within q (price q u) :=
  Machine.within C ⟨(Nat.le_add_right _ _).trans (ok.length.trans room), build, decision⟩

end Machine
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
