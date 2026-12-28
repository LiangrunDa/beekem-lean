module

public import Proofs.BeeKEM.Security.SelectEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (F : Plan m q L) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (r : Fin L)

def firstTree (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  let M := F.mask i r
  tree F hh fill k pad i r (table x) (book M x) (stage M hh fill x 0)
    (A (Derived.tags x)) (raw g x)

variable {K : Keys P} {x : Draw P m q h} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (go : Matches g e f) (v : Valid K x)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include go v in
theorem root_eq (M : Mask m q) (p : Public.Root (User m) P)
    (lt : p.tree.depth < h) (ok : 0 < p.op ∧ p.op ≤ q+1) :
    let z := recoinAll M.allow x
    f z p.op ((generate m q h hh K e).rootOutput z p) = Plain.read hh pad (raw g x) p := by
  intro z
  change Valid K z at v
  rw [Plain.root_eq hh e pad v p lt ok, Plain.read, ite_eq_left ok, Plain.read, ite_eq_left ok,
    Plain.raw, go]
  rfl

include go v limit room

theorem firstTree_eq :
    let M := F.mask i r
    let B := monitor M (table x) (book M x) (A (Derived.tags x))
    (generate m q h hh K e).derivedView f (fun _ ↦ B) k (recoinAll M.allow x) =
      firstTree F hh g fill k A pad i r x := by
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
    (ready : Ready F hh K e f (A (Derived.tags x)) k (recoinAll (F.mask i r).allow x))
    (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let z := recoinAll (F.mask i r).allow x
    let view := D.derivedView f (fun y ↦ A (Derived.tags y)) k z
    accept F.part k i r (view.eval p) ↔ accept F.part k i r ((firstTree F hh g fill k A pad i r x).eval p) := by
  intro D z view
  have eq := firstTree_eq F hh g fill k A pad i r go v limit room
  dsimp only at eq
  rw [← eq]
  exact Gate.view_both_iff (check (F.mask i r) (table x)) (known (book (F.mask i r) x))
    D f k (A (Derived.tags x)) z (accept F.part k i r) (fun _ ht ↦ ht.1.1.2)
    (fun y score ↦ (ready i r y score).1) (fun y score ↦ (ready i r y score).2) p

end Proofs.BeeKEM.Security.Live.Wide.Select
