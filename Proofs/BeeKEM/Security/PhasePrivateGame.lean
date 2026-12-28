module

public import Proofs.BeeKEM.Security.PhasePrivateTape
public import Proofs.BeeKEM.Security.ConcreteScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

variable {U Ω S R : Type} (G : Game U Ω S R) (n : Nat)

def game : Game U (Bits n × Ω) S (Tag.Reply (Bits n) R) where
  init k x := ((G.init k x.2).1,some x.1,(G.init k x.2).2)
  graph := G.graph
  call k x s r b :=
    let a := G.call k x.2 s r b
    {a with reply := (none,a.reply)}

theorem execute (k : Nat) (x : Bits n × Ω) (w : Nat → Bool) (j : Nat) (s : S)
    (a : Strategy U R) :
    (game G n).execute k x w j s (Tag.up a) = G.execute k x.2 w j s a := by
  induction a generalizing j s with
  | stop => rfl
  | ask r next ih =>
    rw [Tag.up,Game.execute,Game.execute]
    dsimp only [game] at ih ⊢
    rw [ih]
    cases r <;> rfl

variable {X : Nat → Type} {r : Nat → Nat} (A : DrawCode r X) (z : Nat)
    (play : X z → Game.Player U R)

def actor : Game.Player U (Tag.Reply (Bits (r z)) R) :=
  Tag.compile fun u ↦ play (read A z u).value

theorem run (k : Nat) (w : Nat → Bool) (x : Bits (r z) × Ω) :
    (game G (r z)).run (actor A z play) k w x =
      G.run (play (read A z x.1).value) k w x.2 :=
  execute G _ k x w 0 (G.init k x.2).1 _

theorem queryBound (q : Nat) (h : ∀ a, Game.QueryBound (play a) q) :
    Game.QueryBound (actor A z play) q := Tag.compile_queries.mpr fun _ ↦ h _

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : Nat)

def Observable : Prop :=
  ∀ a (b : Bool), MeasurableSet {ω | Game.Accept k true (G.run (play a) k (fun _ ↦ b) ω)}

theorem measurable (obs : Observable G z play k) (b : Bool) :
    MeasurableSet {x | Game.Accept k true
      ((game G (r z)).run (actor A z play) k (fun _ ↦ b) x)} := by
  simp only [run]
  exact FreshTape.sections fun u ↦ obs (read A z u).value b

theorem ki (obs : Observable G z play k) :
    (game G (r z)).ki ((uniform (r z)).prod μ) (actor A z play) k =
      |mean fun i : Fin (count r z) ↦ diff (fun b ↦ G.outputProb μ
        (play (fix A i.val z)) k true (fun _ ↦ b))| := by
  let E := fun b a ↦ {ω | Game.Accept k true (G.run (play a) k (fun _ ↦ b) ω)}
  have eq := signed μ A z E (fun b a ↦ obs a b)
  simp only [Game.ki,Game.outputProb,run]
  exact congrArg (fun v : ℝ ↦ |v|) eq

end Proofs.BeeKEM.Security.Live.Phase.Private
