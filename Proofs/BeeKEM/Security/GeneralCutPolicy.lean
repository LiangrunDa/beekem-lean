module

public import Proofs.BeeKEM.Security.GeneralCutLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

structure Book (U : Type) where
  updated : List U
  requested : List (U × Nat)
  delivered : List (U × Nat × U)
  compromised : Bool

variable {U Ω : Type} {P : Suite} {n : Nat} {b : Book U}
  {r : Request U} {z : Response U P n} {x u : U} {ctr : Nat}

namespace Book

def start : Book U := ⟨[], [], [], false⟩

def Allows (b : Book U) : Request U → Prop
  | .add _ x => x ∉ b.updated
  | .challenge .. => b.compromised = false
  | .compromise x => ∀ u ctr, (u, ctr) ∈ b.requested → x = u ∨ (u, ctr, x) ∈ b.delivered
  | _ => True

def next (b : Book U) (r : Request U) (z : Response U P n) : Book U :=
  match r with
  | .update x => {b with updated := x :: b.updated}
  | .challenge u ctr => {b with requested := (u, ctr) :: b.requested}
  | .compromise _ => {b with compromised := true}
  | .deliver u ctr x =>
    match z with
    | .inl (.delivered _) => {b with delivered := (u, ctr, x) :: b.delivered}
    | _ => b
  | _ => b

theorem keep_update (old : x ∈ b.updated) : x ∈ (b.next r z).updated := by
  cases r with
  | update => exact List.mem_cons_of_mem _ old
  | deliver => rcases z with (_ | _ | _ | _ | _ | _) | _ <;> exact old
  | _ => exact old

theorem keep_request (old : (u, ctr) ∈ b.requested) :
    (u, ctr) ∈ (b.next r z).requested := by
  cases r with
  | challenge => exact List.mem_cons_of_mem _ old
  | deliver => rcases z with (_ | _ | _ | _ | _ | _) | _ <;> exact old
  | _ => exact old

theorem keep_compromise (old : b.compromised = true) : (b.next r z).compromised = true := by
  cases r with
  | compromise => rfl
  | deliver => rcases z with (_ | _ | _ | _ | _ | _) | _ <;> exact old
  | _ => exact old

theorem next_relay (b : Book U) (r : Request U) (z : Response U P n)
    (g : Nat → Bits n → Bits n) (w : Bool) (i : Nat) :
    b.next r (Public.relay g r w i z) = b.next r z := by
  cases r <;> rfl

end Book

def Follows (b : Book U) : Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask r next => b.Allows r ∧ ∀ z, Follows (b.next r z) (next z)

def Scheduled (A : Game.Player U (Response U P n)) : Prop :=
  ∀ initial, Follows Book.start (A (.inl (.ready initial)))

variable [DecidableEq U]

theorem Follows.redirect {a : Strategy U (Response U P n)} (ok : Follows b a)
    (I : Public.Inputs U P) (g : Nat → Bits n → Bits n) (k : Nat) (w : Nat → Bool)
    (s : Public.State U P) (j : Nat) : Follows b (Public.redirect I g k w s j a) := by
  induction a generalizing b s j with
  | stop => trivial
  | ask r next ih =>
    refine ⟨ok.1, ?_⟩
    intro z
    have valid := ok.2 (Public.relay g r (w j) (I.plain k s r).op z)
    rw [Book.next_relay] at valid
    exact ih _ valid _ _

theorem Scheduled.adapt {A : Game.Player U (Response U P n)} (ok : Scheduled A)
    (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (x : Ω) (w : Nat → Bool) :
    Scheduled (D.adapt f k x w A) :=
  fun initial ↦ (ok initial).redirect _ _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Archive
