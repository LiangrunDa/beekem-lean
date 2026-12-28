module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterCurve
public import Proofs.BeeKEM.Security.CommonAdaptiveDecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

structure End (a : User m) where
  second : User m
  others : List (User m)
  distinct : (a :: second :: others).Nodup
  late : Nat

def End.stage (s : End a) (d : Nat) : Stage m :=
  ⟨⟨a,s.second,s.others,s.distinct⟩, d, s.late, fun _ ↦ true⟩

inductive Rule (P : Suite) (a : User m) where
  | finish (s : End a)
  | again (next : List (Pair P) → Rule P a)

abbrev Policy (P : Suite) (a : User m) :=
  Common.Route.Initial P m → List (Pair P) → Rule P a

abbrev Reports (P : Suite) := Nat → List (Pair P)

structure Outcome (a : User m) where
  early : Nat
  last : End a

def Outcome.stage (z : Outcome a) := z.last.stage z.early

def Outcome.window (z : Outcome a) := z.stage.window

namespace Rule

def resolve (read : Reports P) : Rule P a → Nat → Outcome a
  | .finish s, j => ⟨j, s⟩
  | .again next, j => resolve read (next (read (j+2))) (j+1)

def Fits (q : Nat) : Rule P a → Nat → Prop
  | .finish s, j => (s.stage j).budget ≤ q
  | .again next, j => ∀ z, Fits q (next z) (j+1)

variable (r : Rule P a) (read other : Reports P) (d : Nat)

theorem early : d ≤ (resolve read r d).early := by
  induction r generalizing d with
  | finish => exact le_rfl
  | again next ih => exact (Nat.le_succ d).trans (ih _ (d+1))

theorem covered (ok : r.Fits q d) : (resolve read r d).stage.budget ≤ q := by
  induction r generalizing d with
  | finish => exact ok
  | again next ih => exact ih _ (d+1) (ok _)

theorem replay (same : ∀ i, d+1 < i → i ≤ (resolve read r d).early+1 → read i = other i) :
    resolve read r d = resolve other r d := by
  induction r generalizing d with
  | finish => rfl
  | again next ih =>
    have hi := early (next (read (d+2))) read (d+1)
    have head := same (d+2) (Nat.lt_succ_self _) (Nat.succ_le_succ hi)
    rw [resolve, resolve, ← head]
    exact ih _ (d+1) (fun i low ↦ same i (by omega))

end Rule

def Fits (q : Nat) (plan : Policy P a) := ∀ reg held, (plan reg held).Fits q 0

def outcome (plan : Policy P a) (keys : Common.Route.Initial P m) (read : Reports P) :=
  Rule.resolve read (plan keys (read 1)) 0

variable (plan : Policy P a) (keys : Common.Route.Initial P m) (read other : Reports P)

theorem covered (ok : Fits q plan) : (outcome plan keys read).stage.budget ≤ q :=
  Rule.covered _ read 0 (ok _ _)

theorem replay (same : ∀ i, 0 < i → i ≤ (outcome plan keys read).early+1 → read i = other i) :
    outcome plan keys read = outcome plan keys other := by
  have first := same 1 Nat.zero_lt_one (Nat.succ_pos _)
  unfold outcome
  rw [← first]
  exact Rule.replay _ _ _ _ (fun i lo ↦ same i (by omega))

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
