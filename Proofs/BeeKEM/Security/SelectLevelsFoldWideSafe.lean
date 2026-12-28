module

public import Proofs.BeeKEM.Security.SelectLevelsFoldWideCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Many

variable {u : Transcript (User m)} {lo hi : Nat} {B : Fin R → Table m q}

variable {A : Veil.Player (User m) P n}

def Safe (B : Fin R → Table m q) (k : Nat) (A : Veil.Player (User m) P n) : Prop :=
  ∀ ⦃Ω : Type⦄ (D : Data (User m) Ω P n) (f : Transform Ω n) (w : Nat → Bool) (ω : Coins Ω (Bits n)),
    let t := (D.derived f).game.run A k w ω
    Game.Accept k true t → All B k t

def Fixed (B : Fin R → Table m q) (k : Nat) (A : Veil.Player (User m) P n) : Prop :=
  ∀ ⦃Ω : Type⦄ (D : Data (User m) Ω P n) (f : Transform Ω n) (b : Bool) (ω : Coins Ω (Bits n)),
    let t := (D.derived f).game.run A k (fun _ ↦ b) ω
    Game.Accept k true t → All B k t

theorem safe (B : Fin R → Table m q) (k : Nat) (A : Veil.Player (User m) P n) :
    Safe B k (EndFilter.wrap (check B k) A) := by
  intro Ω D f w ω
  rw [EndFilter.actual]
  exact fun yes ↦ ((pass _ _ _).mp yes).2

theorem Safe.player (good : Safe B k A) (p : Fin lo → Bits n) (le : lo ≤ hi) :
    Fixed B k (Phase.player k hi p A) := by
  intro Ω D f b ω t yes
  have sim := Phase.game_capture D f A k p b le ω
  exact (good D f _ _ (sim.score.mp yes)).follows (follows sim)

theorem Safe.stage (good : Safe B k A) (J : Phase.Partition Q N) (r : Phase.Seed n N Q) :
    Fixed B k (Phase.stage J k r A) := by
  intro Ω D f b ω
  let y := Phase.ticket n N Q r
  exact good.player (Phase.truncate ((J.ord y.1).trans (J.le y.1)) y.2) (J.ord y.1) D f b ω

theorem Fixed.trim {X I : Type} [DecidableEq I] (good : Fixed B k A)
    (F : Route.Plan (User m) (Response (User m) P n) X I) (i : I) :
    Fixed B k (F.trim i A) := by
  intro Ω D f b ω t yes
  let G := (D.derived f).game
  rcases (F.policy i).stops G A k b ω with same | ⟨_,_,_,eq⟩
  · have e : t = G.run A k (fun _ ↦ b) ω := same false
    rw [e] at yes ⊢
    exact good D f b ω yes
  have rejected : t.guess = false := congrArg Transcript.guess eq
  exact (Bool.false_ne_true (rejected.symm.trans yes.2)).elim

end Many

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
