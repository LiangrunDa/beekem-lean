module

public import Proofs.BeeKEM.Security.LiveAdaptiveLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

namespace Free

variable {n h l : Nat}

structure Rules (U : Type) (P : Suite) (n h : Nat) where
  read : Choice U P n
  rotations : List (Response U P n) → Fin (h+1)
  guess : Round.Judge U P n

def Rules.compile (s : Rules U P n h) : Decisions U P n h :=
  ⟨fun _ ↦ false, s.read, s.rotations, s.guess⟩

def absorb (s : Decisions U P n h) : Rules U P n h :=
  ⟨fun u c hs ↦ s.lock u || s.read u c hs, s.rotations, s.guess⟩

theorem choose_eq (s : Rules U P n h) (u : U) (c : Nat) (hs : List (Response U P n)) :
    choose s.compile.lock s.compile.read hs (.challenge u c) =
      if s.read u c hs then .challenge u c else .reveal u c := by
  simp [Rules.compile, choose]

theorem execute_absorb (s : Decisions U P n h) (tail : Tail U P n)
    (rs : List (Request U)) (hs : List (Response U P n)) :
    execute (absorb s).compile.lock (absorb s).compile.read tail rs hs =
      execute s.lock s.read tail rs hs := by
  induction rs generalizing hs with
  | nil => rfl
  | cons r rs ih =>
    have eq : choose (absorb s).compile.lock (absorb s).compile.read hs r =
        choose s.lock s.read hs r := by
      cases r <;> simp [choose, absorb, Rules.compile]
    simp only [execute, eq]
    exact congrArg (Strategy.ask _) (funext fun rep ↦ ih (hs ++ [rep]))

variable [DecidableEq U]

def player (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Rules U P n h) :=
  Adaptive.player a b xs p watch s.compile

theorem player_absorb (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (s : Decisions U P n h) :
    player a b xs p watch (absorb s) = Adaptive.player a b xs p watch s := by
  funext hello
  exact execute_absorb s _ _ [hello]

theorem bound (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Rules U P n h) :
    Game.QueryBound (player a b xs p watch s) (Broadcast.capacity xs.length p h + 1) :=
  Adaptive.bound a b xs p watch s.compile

structure Script (U : Type) (P : Suite) (n l h : Nat) where
  side : Fin 2
  p : Fin (l+1)
  watch : Watch
  rules : Rules U P n h

def Script.compile (s : Script U P n l h) : Adaptive.Script U P n l h :=
  ⟨s.side, s.p, s.watch, s.rules.compile⟩

abbrev Pick (U : Type) (P : Suite) (n l h : Nat) := (U → P.PK) → Script U P n l h

def dynamic (a b : U) (xs : List U) (pick : Pick U P n l h) :=
  Adaptive.dynamic a b xs (fun pk ↦ (pick pk).compile)

namespace Family

open Wide
open Broadcast.Family (plain)

variable {P : Nat → Suite} {bits m l h : Nat → Nat}

local notation "Q" => Broadcast.Family.budget m l h

abbrev Picks (P : Nat → Suite) (bits m l h : Nat → Nat) :=
  ∀ z, Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

abbrev TaggedPicks (P : Nat → Suite) (bits m l h : Nat → Nat) :=
  ∀ z, (Wide.Slot (Broadcast.Family.budget m l h z) → (P z).PK) →
    Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

def actors (pick : Picks P bits m l h) : Actors P bits (All.count m) :=
  fun z ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z)

def tagged (pick : TaggedPicks P bits m l h) : Derived.Actors P bits (All.count m) Q :=
  fun z tag ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z tag)

theorem adaptive (pick : Picks P bits m l h) :
    Adaptive.Family.Allowed m Q (plain _ (actors pick)) :=
  Adaptive.Family.adaptive (m := m) (l := l) (h := h) (fun z pk ↦ (pick z pk).compile)

theorem adaptive_tag (pick : TaggedPicks P bits m l h) :
    Adaptive.Family.Allowed m Q (tagged pick) :=
  Adaptive.Family.adaptive_tag (m := m) (l := l) (h := h) (fun z t pk ↦ (pick z t pk).compile)

end Family

end Free

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
