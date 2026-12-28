module

public import Proofs.BeeKEM.Security.LiveAdaptiveFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (lock : U → Bool) (read : Choice U P n)

def online (st : Public.State U P) (j : Nat) (hs : List (Response U P n)) :
    List (Request U) → List (Request U) × List (Response U P n)
  | [] => ([], hs)
  | r :: rs =>
    let req := choose lock read hs r
    let a := I.plain k st req
    let ys := hs ++ [Public.responseAt out t w j req a]
    let next := online a.state (j + req.cost) ys rs
    (req :: next.1, next.2)

variable (st : Public.State U P) (j : Nat) (hs : List (Response U P n)) (rs : List (Request U))

local notation "walk" => online I k out t w lock read

theorem replay :
    let z := walk st j hs rs
    List.Forall₂ (Route lock) rs z.1 ∧ z.2 = hs ++ responses I k out t w st j z.1 := by
  induction rs generalizing st j hs with
  | nil => exact ⟨.nil, (List.append_nil _).symm⟩
  | cons r rs ih =>
    let req := choose lock read hs r
    let a := I.plain k st req
    let ys := hs ++ [Public.responseAt out t w j req a]
    obtain ⟨edits, eq⟩ := ih a.state (j + req.cost) ys
    refine ⟨.cons (chosen ..) edits, ?_⟩
    rw [show ys = _ from rfl, List.append_assoc] at eq
    exact eq

theorem appended (rw : List (Request U)) :
    let left := walk st j hs rs
    let right := walk (feed I k st left.1) (j + challengeCount (record I k st left.1)) left.2 rw
    walk st j hs (rs ++ rw) = (left.1 ++ right.1, right.2) := by
  induction rs generalizing st j hs with
  | nil => rfl
  | cons r rs ih =>
    let req := choose lock read hs r
    let a := I.plain k st req
    let ys := hs ++ [Public.responseAt out t w j req a]
    let z := walk a.state (j + req.cost) ys rs
    let tr : Transcript U := ⟨Public.graph st, record I k a.state z.1, false, false⟩
    have cost : challengeCount (record I k st (req :: z.1)) =
        req.cost + challengeCount (record I k a.state z.1) := tr.count req a
    have next := ih a.state (j + req.cost) ys
    dsimp only [List.cons_append, online]
    rw [cost, ← Nat.add_assoc]
    exact congrArg (fun p ↦ (req :: p.1, p.2)) next

theorem unchanged (zero : challengeCount (record I k st rs) = 0) :
    walk st j hs rs = (rs, hs ++ responses I k out t w st j rs) := by
  induction rs generalizing st j hs with
  | nil => exact Prod.ext rfl (List.append_nil _).symm
  | cons r rs ih =>
    let a := I.plain k st r
    let tr : Transcript U := ⟨Public.graph st, record I k a.state rs, false, false⟩
    have cost : challengeCount (record I k st (r :: rs)) =
        r.cost + challengeCount (record I k a.state rs) := tr.count r a
    rw [cost, Nat.add_eq_zero_iff] at zero
    have same : choose lock read hs r = r := by
      have free := zero.1
      cases r <;> first | rfl | contradiction
    rw [online, same]
    dsimp only
    rw [ih _ _ _ zero.2, responses, List.append_assoc]
    rfl

theorem online_eval {T A : Type} (save : Transcript U → T)
    (select : List (Response U P n) → A) (tail : A → List (Request U))
    (judge : Round.Judge U P n) :
    let plan := execute lock read (after select tail judge) rs hs
    let z := walk st j hs rs
    let path := perform (fun h ↦ .stop (judge h)) (z.1 ++ tail (select z.2)) hs
    ((I.script k st j save plan).fill out).eval (Controller.schedule w t) =
      ((I.script k st j save path).fill out).eval (Controller.schedule w t) := by
  induction rs generalizing st j hs save with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [execute, online, List.cons_append, perform]
    rw [Public.Inputs.script, Public.Inputs.script, Public.reading_eval, Public.reading_eval]
    exact ih _ _ _ _

theorem online_log {h : Nat} (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (s : Decisions U P n h) :
    let z := online I k out t w s.lock s.read (none, ∅) 0 [.inl (.ready I.initial)]
      (initial a b xs p watch)
    let path := z.1 ++ remaining (a :: b :: xs) (s.rotations z.2)
    ((I.tree (player a b xs p watch s) k).fill out).eval (Controller.schedule w t) =
      ⟨Public.graph (feed I k (none, ∅) path), record I k (none, ∅) path,
        s.guess (.inl (.ready I.initial) :: responses I k out t w (none, ∅) 0 path), false⟩ := by
  rw [Public.Inputs.tree, player, online_eval, Growing.eval]
  rfl

theorem derived_log {Ω : Type} {h : Nat} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Decisions U P n h) :
    let J := D.publicInputs x
    let v := output D f x
    let z := online J k v t w s.lock s.read (none, ∅) 0 [.inl (.ready J.initial)]
      (initial a b xs p watch)
    let path := z.1 ++ remaining (a :: b :: xs) (s.rotations z.2)
    Public.visible ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) =
      ⟨Public.graph (feed J k (none, ∅) path), record J k (none, ∅) path,
        s.guess (.inl (.ready J.initial) :: responses J k v t w (none, ∅) 0 path), false⟩ := by
  rw [D.derived_tree]
  exact online_log _ _ _ _ _ a b xs p watch s

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
