module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat}

structure Status (U : Type) where
  eligible : U → Prop
  updated : U → Prop

namespace Status

def start (us : List U) : Status U := ⟨fun u ↦ u ∈ us, fun _ ↦ False⟩

variable (v : Status U)

def afterUpdate (u : U) : Status U := ⟨v.eligible, fun x ↦ x = u ∨ v.updated x⟩

def afterAdd (u : U) : Status U :=
  ⟨fun x ↦ v.eligible x ∧ (x = u → ¬ v.updated x), v.updated⟩

def permits : Request U → Prop
  | .challenge .. => False
  | .compromise u => v.eligible u
  | _ => True

def observe : Request U → Response U P n → Status U
  | .update u, .inl (.published ..) => v.afterUpdate u
  | .add _ u, .inl (.published ..) => v.afterAdd u
  | _, _ => v

def record : Query U → Status U
  | .update u i => if i = 0 then v else v.afterUpdate u
  | .add _ u i => if i = 0 then v else v.afterAdd u
  | _ => v

theorem eligible_record (q : Query U) {u : U} (h : (v.record q).eligible u) : v.eligible u := by
  cases q <;> first | exact h | (rw [record] at h; split at h <;> first | exact h | exact h.1)

theorem updated_record (q : Query U) {u : U} (h : v.updated u) : (v.record q).updated u := by
  cases q <;> first | exact h | (rw [record]; split <;> first | exact h | exact Or.inr h)

end Status

def Follows (v : Status U) : Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask r go => v.permits r ∧ ∀ reply, Follows (v.observe r reply) (go reply)

def Policy (us : List U) (tail : Wave.Tail U P n) : Prop :=
  ∀ hs, Follows (Status.start us) (tail hs)

structure Rules (U : Type) (P : Suite) (n : Nat) where
  read : Choice U P n
  tail : Wave.Tail U P n

variable [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (s : Rules U P n)

def player : Game.Player U (Response U P n) :=
  fun hello ↦ execute (fun _ ↦ false) s.read s.tail (initial a b xs p watch) [hello]

theorem bound {q : Nat} (limited : ∀ hs, (s.tail hs).Within q) :
    Game.QueryBound (player a b xs p watch s) (q + (initial a b xs p watch).length) :=
  fun _ ↦ execute_within (fun _ ↦ false) s.read limited _ _

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation
