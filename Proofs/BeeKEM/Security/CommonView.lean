module

public import Proofs.BeeKEM.Security.CommonEngine
public import Proofs.BeeKEM.Security.SelectView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

section Conditions

variable (F : Component m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

def Ready (A : Player P n m) (k : Nat) (x : Draw P m q h) : Prop :=
  let D := generate m q h hh K e
  ∀ y, F.Accept (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
    Gate.Passed (check F.mask (table x)) (D.derivedFinal f A k (fun _ ↦ false) (x,y)) ∧
    Screen.Listed (known (book F.mask x)) (Archive.snapshots D k (x,y) (fun _ ↦ false)
      (D.adapt f k x (fun _ ↦ false) A))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Covered (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat) : Prop :=
  ∀ᵐ x ∂draws S m q h, Ready F hh K e f (A (Derived.tags x)) k x

end Conditions

variable (F : Component m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def firstTree (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  let M := F.mask
  tree F hh fill k pad (table x) (book M x) (stage M hh fill x 0)
    (A (Derived.tags x)) (raw g x)

variable {K : Keys P} {x : Draw P m q h} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (go : Matches g e f) (v : Valid K x)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include go v limit room

theorem firstTree_eq :
    let M := F.mask
    let B := monitor M (table x) (book M x) (A (Derived.tags x))
    (generate m q h hh K e).derivedView f (fun _ ↦ B) k (recoinAll M.allow x) =
      firstTree F hh g fill k A pad x := by
  intro M B
  have bound : Game.QueryBound B (q+1) := queries _ _ _ (limit _)
  have many := Plain.positive (open_range hh K e (recoinAll M.allow x) k bound room)
  have eq := tree_eq hh K e M fill k (limit (Derived.tags x)) room v
  dsimp only at eq
  unfold Data.derivedView firstTree tree
  dsimp only
  rw [← eq]
  exact many.tree_roots.fill_eq fun p ok ↦
    root_eq hh g pad go v M p ok.1.2.1 ⟨ok.2,ok.1.2.2.1⟩

theorem replay_iff
    (guess : ∀ t, F.Accept t → t.guess = true)
    (ready : Ready F hh K e f (A (Derived.tags x)) k (recoinAll F.mask.allow x))
    (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let z := recoinAll F.mask.allow x
    let view := D.derivedView f (fun y ↦ A (Derived.tags y)) k z
    F.Accept (view.eval p) ↔ F.Accept ((firstTree F hh g fill k A pad x).eval p) := by
  intro D z view
  have eq := firstTree_eq F hh g fill k A pad go v limit room
  dsimp only at eq
  rw [← eq]
  exact Gate.view_both_iff (check F.mask (table x)) (known (book F.mask x))
    D f k (A (Derived.tags x)) z F.Accept guess
    (fun y score ↦ (ready y score).1) (fun y score ↦ (ready y score).2) p

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
