module

public import Proofs.BeeKEM.PPT.Frontier.TallyFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Machine

open Cslib Turing.MultiTapeTM
open Live Live.Wide
open Inspect (qTag qWho qOp)

abbrev Output := Bool × Bool × Word

def user (M i : Nat) : User M := ⟨min i M,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def candidate (M : Nat) (w : Word) : Request (User M) :=
  let tag := qTag w
  let u := user M (qWho w)
  let arg := left (right (right w))
  let c := Decoder.nat.decode arg
  if tag = 0 then .create u ((viewRead arg).map (user M))
  else if tag = 1 then .add u (user M arg.length)
  else if tag = 2 then .remove u (user M arg.length)
  else if tag = 3 then .update u
  else if tag = 4 then .challenge u c
  else if tag = 5 then .compromise u
  else if tag = 6 then .reveal u c
  else .deliver u c (user M (qOp w))

def parse (M : Nat) (v : Output) : Bool ⊕ Request (User M) :=
  if v.1 then .inl v.2.1
  else if requestCode (candidate M v.2.2) = v.2.2 then .inr (candidate M v.2.2)
  else .inl false

variable {M : Nat}

theorem user_val (i : User M) : user M i.val = i :=
  Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt))

theorem candidate_requestCode (req : Request (User M)) :
    candidate M (requestCode req) = req := by
  have ids (xs : List (User M)) :
      (viewRead (encList encUnary (xs.map Fin.val))).map (user M) = xs := by
    have same : (user M) ∘ Fin.val = (id : User M → User M) := funext user_val
    rw [viewRead, Decoder.decode_enc, List.map_map, same, List.map_id]
  cases req <;> simp only [candidate, requestCode, qTag, qWho, qOp, Inspect.qSeen, left_pair,
    right_pair, TreeStack.size_unary, user_val, Decoder.decode_enc, ids] <;> rfl

theorem parse_command (v : Bool ⊕ Request (User M)) :
    parse M (command requestCode v) = v := by
  cases v <;> simp [parse, command, candidate_requestCode]

theorem parse_inr_iff {v : Output} {req : Request (User M)} :
    parse M v = .inr req ↔ v.1 = false ∧ v.2.2 = requestCode req := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · contradiction
    next no =>
      split at h
      next eq =>
        have same := Sum.inr.inj h
        exact ⟨Bool.eq_false_iff.mpr no,eq.symm.trans (congrArg requestCode same)⟩
      · contradiction
  · rintro ⟨stop,code⟩
    simp [parse, stop, code, candidate_requestCode]

theorem parse_inr {v : Output} {req : Request (User M)} (h : parse M v = .inr req) :
    v.2.2 = requestCode req := (parse_inr_iff.mp h).2

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Machine
