module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m k lo hi Q N : Nat}
    {A : Veil.Player (User m) P n}

open Storage.Many (Follows follows)

structure Property (m : Nat) where
  holds : Transcript (User m) → Prop
  moves : ∀ {t u}, Follows t u → holds t → holds u

theorem visible (t : Transcript (User m)) : Follows (Public.visible t) t := by
  refine ⟨rfl,?_,fun _ ↦ id⟩
  change List.Forall₂ Phase.Weakens t.log t.log
  induction t.log with
  | nil => exact .nil
  | cons q _ ih => exact .cons (.same q) ih

variable {B : Property m}

def Safe (B : Property m) (k : Nat) (A : Veil.Player (User m) P n) : Prop :=
  ∀ ⦃Ω : Type⦄ (D : Data (User m) Ω P n) (f : Transform Ω n) (w : Nat → Bool) (ω : Coins Ω (Bits n)),
    let t := (D.derived f).game.run A k w ω
    Game.Accept k true t → B.holds t

def Fixed (B : Property m) (k : Nat) (A : Veil.Player (User m) P n) : Prop :=
  ∀ ⦃Ω : Type⦄ (D : Data (User m) Ω P n) (f : Transform Ω n) (b : Bool) (ω : Coins Ω (Bits n)),
    let t := (D.derived f).game.run A k (fun _ ↦ b) ω
    Game.Accept k true t → B.holds t

theorem safe {F : EndFilter.Test (User m)} (ok : ∀ t, (F (Public.visible t)).value = true → B.holds t)
    (k : Nat) (A : Veil.Player (User m) P n) : Safe B k (EndFilter.wrap F A) := by
  intro Ω D f w ω
  rw [EndFilter.actual]
  dsimp only
  intro hit
  obtain ⟨same,yes⟩ := EndFilter.kept _ _ hit.2
  rw [same]
  exact ok _ yes

theorem Safe.player (good : Safe B k A) (p : Fin lo → Bits n) (le : lo ≤ hi) :
    Fixed B k (Phase.player k hi p A) := by
  intro Ω D f b ω t yes
  have sim := Phase.game_capture D f A k p b le ω
  exact B.moves (follows sim) (good D f _ _ (sim.score.mp yes))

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

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
