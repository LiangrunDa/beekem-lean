module

public import Proofs.BeeKEM.Security.CommonPrefixClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

structure Item (P : Suite) (n m : Nat) where
  request : Request (User m)
  reply : Response P n m
  width : Nat

abbrev History (P : Suite) (n m : Nat) := List (Item P n m)

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

def follow (j : Nat) (s : Public.State (User m) P) :
    Continuation P n m → History P n m × Transcript (User m)
  | .stop b => ([], ⟨Public.graph s,[],b,false⟩)
  | .ask r next =>
    let ans := actual D f x t w k j s r
    let tail := follow (j+r.cost) ans.1 (next ans.2)
    (⟨r,ans.2,required q s r⟩ :: tail.1,
      tail.2.record r ((D.publicInputs x).plain k s r))

def run (A : Player P n m) :=
  follow D f x t w k 0 (none,∅) (A (.inl (.ready (D.initial x))))

theorem script (j : Nat) (s : Public.State (User m) P)
    (save : Transcript (User m) → Transcript (User m)) (a : Continuation P n m) :
    (((D.publicInputs x).script k s j save a).fill
      (fun p ↦ f x p.op (D.rootOutput x p))).eval (Controller.schedule w t) =
      save (follow D f x t w k j s a).2 := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    rw [Public.Inputs.script, follow]
    dsimp only
    rw [Public.reading_eval]
    exact ih _ _ _ _

theorem run_eq (A : Player P n m) :
    (run D f x t w k A).2 = Public.visible ((D.derived f).game.run A k w (x,t)) := by
  rw [D.derived_tree]
  exact (script D f x t w k 0 (none,∅) id (A (.inl (.ready (D.initial x))))).symm

theorem score_eq (A : Player P n m) :
    Game.Accept k true (run D f x t w k A).2 ↔
      Game.Accept k true ((D.derived f).game.run A k w (x,t)) := by
  rw [run_eq]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
