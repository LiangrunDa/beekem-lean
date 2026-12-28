module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelaySame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

variable {A : Strategy (User m) (Response (User m) P n)}
    {g : Veil.Cache (User m) P} {p : Rule (User m)} {l : Collect.Bag P}
    {x : User m} {e : Nat}

variable (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (bits : Nat → Bool)

theorem no_change (st : Backend (User m) Ω P) :
    let e := (D.derived f).game.call k ω st (skip m) none
    e.state = st ∧ (skip m).record e = .create 0 0 ∧ e.autoWin = false := by
  rcases st with ⟨⟨⟨_,_|_⟩,_⟩,_⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem skips (j d : Nat) (st : Backend (User m) Ω P) (a : Strategy (User m) (Response (User m) P n)) :
    let G := (D.derived f).game
    Same (G.execute k ω bits j st (idleSteps a d)) (G.execute k ω bits j st a) := by
  induction d with
  | zero => exact Same.refl _
  | succ d ih =>
    obtain ⟨state,invalid,auto⟩ := no_change D f k ω st
    simp only [idleSteps,Game.execute,show (skip m).cost = 0 from rfl,ite_true,Nat.add_zero,state]
    exact ih.skip invalid auto

theorem execute (j d : Nat) (st : Backend (User m) Ω P) (a : Strategy (User m) (Response (User m) P n)) :
    let G := (D.derived f).game
    Same (G.execute k ω bits j st (pad d a)) (G.execute k ω bits j st a) := by
  induction a generalizing j d st with
  | stop => exact Same.refl _
  | ask r next ih =>
    rw [pad]
    split
    · exact skips D f k ω bits j d st _
    simp only [Game.execute]
    exact Same.record _ _ (ih _ _ _ _)

theorem accept (d : Nat) (B : Veil.Player (User m) P n) (b : Bool) :
    let G := (D.derived f).game
    Game.Accept k b (G.run (player d B) k bits ω) ↔ Game.Accept k b (G.run B k bits ω) :=
  (execute D f k ω bits 0 d _ _).accept k b

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
