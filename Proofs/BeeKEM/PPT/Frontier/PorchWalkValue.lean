module

public import Proofs.BeeKEM.PPT.Frontier.PorchWalkLoop

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Select.Meter (Actor)
open Inspect (qTag qWho)
open Intake

variable {P : Suite} {M n : Nat} {τ : Type}

private def queried : Bool ⊕ Request (User M) → Option (User M)
  | .inr (.compromise u) => some u
  | _ => none

private theorem queried_some {v : Bool ⊕ Request (User M)} {u : User M} (h : queried v = some u) :
    v = .inr (.compromise u) := by
  rcases v with b | req
  · contradiction
  cases req <;> simp [queried] at h
  rw [h]

private theorem hop_move (a : Driver) (x : Input) (j : User M) (s : Word)
    (v : Bool ⊕ Request (User M)) (eq : a.move s = command requestCode v) :
    hop a (x,j.val) (present s) =
      match queried v with
      | none => present s
      | some u =>
        if j.val = u.val then absent else present (a.resume (s, reply x u.val)) := by
  rcases v with b | req
  · simp only [hop, present, left_pair, right_pair, ite_true, eq, command, queried]
  cases req <;> simp only [hop, present, left_pair, right_pair, ite_true, eq, command,
    queried, qTag, qWho, requestCode, TreeStack.size_unary] <;> rfl

private theorem walk_step (pk : User M → P.PK) (sk : User M → P.SK)
    (V : Actor (User M) (Phase.Answer (User M) P n) τ) (f : Nat) (s : τ) (j : User M) :
    walk pk sk (V.compile (f+1) s) j =
      match queried (V.move s).value with
      | none => true
      | some u => decide (j ≠ u) && walk pk sk (V.compile f (V.resume s (blank pk sk u)).value) j := by
  rw [Actor.compile]
  cases (V.move s).value with
  | inl b => rfl
  | inr req => cases req <;> rfl

private theorem absent_short (c d : Nat) (x : Input) : absent.length ≤ cap c d x := by
  simp only [absent, TreeStack.size_pair, List.length_nil, cap]
  omega

private theorem absent_fixed (a : Driver) (c d : Nat) (x : Point) :
    step a c d x absent = absent := by
  have no : hop a x absent = absent := by
    simp [hop, absent, left_pair]
  rw [step, no, List.take_of_length_le (absent_short c d x.1)]

variable {a : Driver} {V : Actor (User M) (Phase.Answer (User M) P n) τ}
    {start resp : Phase.Answer (User M) P n → Word} {e : τ → Word} {budget c d : Nat}
    {bound : Nat → Nat} {x : Input} {i : Nat} {s : τ}

theorem state_short (acts : Acts a V requestCode start resp e budget bound)
    (fit : ∀ b, bound b ≤ c * (b+1)^d) (seen : Limited V start resp (room x) i s)
    (le : i ≤ budget) : (present (e s)).length ≤ cap c d x := by
  have he := (acts.size _ _ _ seen le).trans (fit _)
  simp only [present, TreeStack.size_pair, List.length_singleton, cap]
  omega

theorem loop_value (pk : User M → P.PK) (sk : User M → P.SK)
    (acts : Acts a V requestCode start resp e budget bound)
    (fit : ∀ b, bound b ≤ c * (b+1)^d)
    (code : ∀ u : User M, reply x u.val = resp (blank pk sk u))
    (short : ∀ u : User M, (resp (blank pk sk u)).length ≤ room x)
    (j : User M) (f : Nat) (seen : Limited V start resp (room x) i s) (le : i + f ≤ budget) :
    live ((step a c d (x,j.val))^[f] (present (e s))) = walk pk sk (V.compile f s) j := by
  induction f generalizing s i with
  | zero =>
    simp only [Function.iterate_zero_apply, live, present, left_pair, decide_true, Actor.compile, walk]
  | succ f ih =>
    have move := acts.move i s seen.reached (by omega)
    have eq := hop_move a x j (e s) _ move
    rw [walk_step, Function.iterate_succ_apply]
    cases h : queried (V.move s).value with
    | none =>
      rw [h] at eq
      have fixed : step a c d (x,j.val) (present (e s)) = present (e s) := by
        rw [step, eq, List.take_of_length_le (state_short acts fit seen (by omega))]
      rw [fixed, Function.iterate_fixed fixed]
      simp [live, present, left_pair]
    | some u =>
      rw [h] at eq
      by_cases hit : j = u
      · subst u
        simp only [ite_true] at eq
        have done : step a c d (x,j.val) (present (e s)) = absent := by
          rw [step, eq, List.take_of_length_le (absent_short c d x)]
        rw [done, Function.iterate_fixed (absent_fixed a c d (x,j.val))]
        simp [live, absent, left_pair]
      · have ne : j.val ≠ u.val := fun e ↦ hit (Fin.ext e)
        have req := queried_some h
        have resume := acts.resume i s seen.reached (by omega) _ req (blank pk sk u)
        have next := Limited.after seen req (blank pk sk u) (short u)
        simp only [ite_eq_right ne, code, resume] at eq
        have ok : step a c d (x,j.val) (present (e s)) =
            present (e (V.resume s (blank pk sk u)).value) := by
          rw [step, eq, List.take_of_length_le (state_short acts fit next (by omega))]
        rw [ok, ih next (by omega)]
        simp [hit]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
