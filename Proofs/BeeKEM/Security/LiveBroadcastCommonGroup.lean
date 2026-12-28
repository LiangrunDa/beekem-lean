module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonSecure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive

variable {n r : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (p : Nat) (watch : Watch) (pick : List (Response U P n) → Individual.Plan U r)
    (judge : Round.Judge U P n)

def rules (pick : List (Response U P n) → Individual.Plan U r) (judge : Round.Judge U P n) :
    Individual.Rules U P n r :=
  ⟨fun _ _ _ ↦ true, pick, judge⟩

def group (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (pick : List (Response U P n) → Individual.Plan U r) (judge : Round.Judge U P n) :=
  Individual.player a b xs p watch (rules pick judge)

theorem group_bound (a b : U) (xs : List U) :
    Game.QueryBound (group a b xs p watch pick judge) (Broadcast.capacity xs.length p r + 1) :=
  Individual.bound _ _ _ _ _ _

theorem group_policy {m : Nat} {a b : User m} {xs : List (User m)}
    (pick : List (Response (User m) P n) → Individual.Plan (User m) r)
    (judge : Round.Judge (User m) P n) (good : (a :: b :: xs).Nodup) :
    Policy a p xs.length (group a b xs p watch pick judge) :=
  policy (s := Continuation.individual _ (rules pick judge)) (watch := watch) good
    (fun _ ↦ rfl) (Continuation.from_individual _ _ _ _ _ _)

variable (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (w : Nat → Bool) (g : Public.Group U P)

theorem all_answers (c : U → Nat) (tree : Tree U P) (e j : Nat)
    (hs : List (Response U P n)) (us : List U) :
    (window I out t w (fun _ ↦ false) (fun _ _ _ ↦ true) c tree g e j hs us).2 =
      answers I out t w c tree g e j us := by
  induction us generalizing g e j hs with
  | nil => rfl
  | cons u us ih => exact congrArg (List.cons _) (congrArg (List.cons _) (ih _ _ _ _))

def before (a b : U) (xs : List U) (p : Nat) (watch : Watch) (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool) (g : Public.Group U P) :=
  let us := a :: b :: xs
  let e := target p xs.length
  start I k out t w a b xs p watch ++ middle I out t w g us (counter a e) e

theorem gathered :
    Individual.gathered I k out t w a b xs p watch (rules pick judge) g =
      before a b xs p watch I k out t w g := by
  unfold Individual.gathered Individual.wave Adaptive.round rules before middle
  dsimp only
  rw [all_answers, List.append_assoc]

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (good : (a :: b :: xs).Nodup)

include good

theorem group_result :
    let tr := (D.derived f).game.run (group a b xs p watch pick judge) k w (x,t)
    let I := D.publicInputs x
    let val := output D f x
    ∃ g d,
      let history := before a b xs p watch I k val t w g
      let plan := pick history
      let us := a :: b :: xs
      let e := target p xs.length
      Individual.Completed I a b xs p watch g d (records (counter a e) e us)
        plan.times plan.expose tr ∧
      ∃ tail, tr.guess = judge (history ++ tail) := by
  obtain ⟨g, d, done, answer⟩ := Individual.derived k t w p watch (rules pick judge) D f x good
  rw [gathered] at done
  dsimp only [Individual.wave, Adaptive.round, rules] at done
  rw [Individual.full] at done
  rw [Individual.replies, gathered] at answer
  exact ⟨g,d,done,_,answer⟩

theorem group_realized :
    let tr := (D.derived f).game.run (group a b xs p watch pick (fun _ ↦ true)) k w (x,t)
    let I := D.publicInputs x
    ∃ g, Prepared a b xs p g ∧
      Individual.Realized I a b xs p watch (pick (before a b xs p watch I k (output D f x) t w g)) tr := by
  obtain ⟨g, d, done, _, answer⟩ := group_result p watch pick (fun _ ↦ true) k t w D f x good
  exact ⟨g, done.timeline.prepared, g, d, done, answer⟩
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
