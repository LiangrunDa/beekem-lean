module

public import Proofs.BeeKEM.Security.LiveGuardWindow
public import Proofs.BeeKEM.Security.GeneralSeriesCovered

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Rollover

open Series

variable {P : Suite} {n : Nat} (u : Bool) (go : Fork.Tail P n) (k : Nat)

def chain : Nat → Fork.Tail P n
  | 0 => go
  | m + 1 => fun h ↦ .ask (.update u) fun z ↦ chain m (h ++ [z])

theorem chain_admits (ok : PolicyOpen go) : PolicyOpen (chain u go k) := by
  induction k with
  | zero => exact ok
  | succ m ih => exact fun _ ↦ ⟨trivial, fun _ ↦ ih _⟩

theorem chain_timely (x : Bool) (ok : ∀ h, Timely x true (go h)) :
    ∀ h, Timely x true (chain u go k h) := by
  induction k with
  | zero => exact ok
  | succ m ih => exact fun _ ↦ ⟨trivial, fun _ ↦ ih _⟩

theorem chain_bound {q : Nat} (ok : ∀ h, (go h).Within q) :
    ∀ h, (chain u go k h).Within (q + k) := by
  induction k with
  | zero => exact ok
  | succ m ih => exact fun _ _ ↦ ih _

variable (guess : Fork.Judge P n)

def disclose : Fork.Tail P n :=
  fun h ↦ .ask (.compromise false) fun left ↦ .ask (.compromise true) fun right ↦
    .stop (guess (h ++ [left, right]))

def tail : Fork.Tail P n :=
  fun h ↦
    .ask (.update false) fun left ↦
    .ask (.update true) fun right ↦
    .ask (.deliver false 3 true) fun toB ↦
    .ask (.deliver true 1 false) fun toA ↦
    .ask (.challenge false 3) fun a ↦
    .ask (.challenge true 1) fun b ↦
      chain false (chain true (disclose guess) k) k (h ++ [left, right, toB, toA, a, b])

def player := Series.player (tail k guess)

theorem policy : PolicyOpen (tail k guess) := by
  intro h
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦
    ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ?_⟩⟩⟩⟩⟩⟩
  exact chain_admits false _ k (chain_admits true (disclose guess) k
    (fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩)) _

theorem scheduled : Scheduled u (tail k guess) := by
  intro h
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦
    ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ?_⟩⟩⟩⟩⟩⟩
  have last (x : Bool) : ∀ h, Timely x true (disclose guess h) :=
    fun _ ↦ ⟨.inr rfl, fun _ ↦ ⟨.inr rfl, fun _ ↦ trivial⟩⟩
  cases u <;> exact chain_timely false _ k _ (chain_timely true _ k _ (last _)) _

theorem covered : CoveredQueries u (tail k guess) := .inl (scheduled u k guess)

theorem bound : Game.QueryBound (player k guess) (2*k + 11) := by
  rw [show 2*k + 11 = (2+k+k+6)+3 by omega]
  apply query_bound (q := 2+k+k+6)
  intro h _ _ _ _ _ _
  have last : ∀ h, (disclose guess h).Within 2 := fun _ _ _ ↦ trivial
  exact chain_bound false _ k (chain_bound true _ k last) _

end Proofs.BeeKEM.Security.Live.Rollover
