module

public import Proofs.BeeKEM.Security.LaterView
public import Proofs.BeeKEM.Security.GeneralCutScheduled

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

def Ready : Prop :=
  let D := generate m q h hh K e
  ∀ (i : Slot q) y, Screen.Accept k i.val ((D.derived f).game.run B k (fun _ ↦ false) (x,y)) →
    Screen.Listed (known (book hh i x)) (Archive.snapshots D k (x,y) (fun _ ↦ false)
      (D.adapt f k x (fun _ ↦ false) B))

def Timely : Prop :=
  let D := generate m q h hh K e
  ∀ (i : Slot q) y, let r := (D.derived f).game.run B k (fun _ ↦ false) (x,y)
    Screen.Accept k i.val r → Archive.CutLog r.log (i.val+1)

theorem ready_of_log (queries : Game.QueryBound B (q+1))
    (ok : Timely hh K e f B k x) : Ready hh K e f B k x := by
  intro i y score u z observed p mem
  obtain ⟨a, c, challenge⟩ := score.2.1
  exact recognizes hh i (held_after_log hh K e f k (x,y) (fun _ ↦ false) B i queries
    score.1.1 challenge score.2.2 (ok i y score) u z observed p mem)

theorem timely_of_policy (policy : Archive.Policy B) : Timely hh K e f B k x := by
  intro i y r score
  obtain ⟨a, c, challenge⟩ := score.2.1
  exact policy.cut (generate m q h hh K e) f k (x,y) (fun _ ↦ false) challenge (Nat.succ_pos _)

theorem ready_of_policy (queries : Game.QueryBound B (q+1)) (policy : Archive.Policy B) :
    Ready hh K e f B k x :=
  ready_of_log hh K e f B k x queries (timely_of_policy hh K e f B k x policy)

variable {K e k x} {decode : Bits n → P.SK} {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}

theorem replay_iff (parse : Function.LeftInverse decode e) (fill : P.SK)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (v : Valid K x) (ready : Ready hh K e (Derived.transform enc decode) (A (Derived.tags x)) k x)
    (i : Slot q) (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let view := D.derivedView (Derived.transform enc decode) (fun w ↦ A (Derived.tags w)) k x
    Screen.Accept k i.val (view.eval p) ↔
      Screen.Accept k i.val ((firstTree hh fill k A enc i x).eval p) := by
  intro D view
  have eq := firstTree_eq hh fill k A enc i parse queries room v
  dsimp only at eq
  rw [← eq]
  exact Screen.view_iff (known (book hh i x)) D (Derived.transform enc decode) k
    (A (Derived.tags x)) x (Screen.Accept k i.val) (fun _ ht ↦ ht.1.2) (ready i) p

end Proofs.BeeKEM.Security.Live.Wide.Later
