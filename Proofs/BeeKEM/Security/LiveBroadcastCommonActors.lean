module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive

structure Decisions (U : Type) (P : Suite) (n r : Nat) where
  watch : Watch
  pick : List (Response U P n) → Individual.Plan U r
  judge : Round.Judge U P n

variable {n r m : Nat} [DecidableEq U]

abbrev Picks (U : Type) (P : Suite) (n r : Nat) :=
  (U → P.PK) → Decisions U P n r

def responsive (a b : U) (xs : List U) (p : Nat) (pick : Picks U P n r) :
    Game.Player U (Response U P n)
  | .inl (.ready pk) =>
    let s := pick pk
    group a b xs p s.watch s.pick s.judge (.inl (.ready pk))
  | _ => .stop false

theorem responsive_bound (a b : U) (xs : List U) (p : Nat) (pick : Picks U P n r) :
    Game.QueryBound (responsive a b xs p pick) (Broadcast.capacity xs.length p r + 1) := by
  intro hello
  unfold responsive
  split
  · exact group_bound _ _ _ _ _ _ _ _
  · trivial

theorem responsive_policy {a b : User m} {xs : List (User m)} (p : Nat)
    (pick : Picks (User m) P n r) (good : (a :: b :: xs).Nodup) :
    Policy a p xs.length (responsive a b xs p pick) :=
  fun pk ↦ group_policy p (pick pk).watch (pick pk).pick (pick pk).judge good pk

def independentPick (P : Suite) (n r : Nat) (a b : U) (xs : List U) (p : Nat) (watch : Watch) :
    Picks U P (n+1) r :=
  fun _ ↦ ⟨watch, decideGroup a b xs p watch r (independently a b xs), fun _ ↦ true⟩

theorem responsive_independent {Ω : Type} (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (a b : U) (xs : List U) (p r k : Nat) (watch : Watch) (w : Nat → Bool)
    (ω : SingleChallenge.Coins Ω (Bits (n+1))) :
    (D.derived f).game.run (responsive a b xs p (independentPick P n r a b xs p watch)) k w ω =
      (D.derived f).game.run (playGroup a b xs p watch r (independently a b xs)) k w ω := rfl

namespace Family

variable {P : Nat → Suite} {bits m p r : Nat → Nat}

local notation "M" => All.count m
local notation "Q" => Broadcast.Family.budget m p r

abbrev OriginalPicks (P : Nat → Suite) (bits m r : Nat → Nat) :=
  ∀ z, Picks (All.People (m z)) (P z) (bits z) (r z)

abbrev TaggedPicks (P : Nat → Suite) (bits m p r : Nat → Nat) :=
  ∀ z, (Wide.Slot (Broadcast.Family.budget m p r z) → (P z).PK) →
    Picks (All.People (m z)) (P z) (bits z) (r z)

def plain (p : Nat → Nat) (pick : OriginalPicks P bits m r) : Actors P bits M :=
  fun z ↦ responsive 0 (All.second (m z)) (All.guests (m z)) (p z) (pick z)

def announced (pick : TaggedPicks P bits m p r) : Derived.Actors P bits M Q :=
  fun z tag ↦ responsive 0 (All.second (m z)) (All.guests (m z)) (p z) (pick z tag)

theorem allowed_plain (p : Nat → Nat) (pick : OriginalPicks P bits m r) :
    Original (fun _ ↦ 0) p m (Broadcast.Family.budget m p r) (plain p pick) := by
  refine ⟨fun z ↦ ?_, fun _ ↦ capacity _ _ _, fun z ↦ ?_⟩
  · have limited := responsive_bound 0 (All.second (m z)) (All.guests (m z)) (p z) (pick z)
    rw [All.size] at limited
    exact limited
  · have ok := responsive_policy (p z) (pick z) (All.distinct (m z))
    rw [All.size] at ok
    exact ok

theorem allowed_tagged (pick : TaggedPicks P bits m p r) :
    Allowed (fun _ ↦ 0) p m (announced pick) := by
  refine ⟨fun z tag ↦ ?_, fun _ ↦ capacity _ _ _, fun z tag ↦ ?_⟩
  · have limited := responsive_bound 0 (All.second (m z)) (All.guests (m z)) (p z) (pick z tag)
    rw [All.size] at limited
    exact limited
  · have ok := responsive_policy (p z) (pick z tag) (All.distinct (m z))
    rw [All.size] at ok
    exact ok

end Family
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
