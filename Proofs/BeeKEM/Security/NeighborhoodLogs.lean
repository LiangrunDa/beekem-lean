module

public import Proofs.BeeKEM.Security.NeighborhoodPublic
public import Proofs.BeeKEM.Security.SelectProtocol
public import Proofs.BeeKEM.Security.SelectCostMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L R : Nat}

abbrev Condition (m q : Nat) := Slot q → Transcript (User m) → Prop

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat)

def Checked (test : Condition m q) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ (i : Slot q) y,
    let D := generate m q h hh K e
    let t := (D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y)
    Screen.Accept k i.val (Public.visible t) → test i t

variable {hh K e f S A k} {test test' : Condition m q} {C : Menu m q L}

theorem Checked.mono (ok : Checked hh K e f S A k test)
    (le : ∀ i t, test i t → test' i t) : Checked hh K e f S A k test' :=
  Filter.Eventually.mono ok fun _ done i y score ↦ le _ _ (done i y score)

theorem Checked.scope (ok : Checked hh K e f S A k (C.CoversRequired k))
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Select.Scope (C.byRequired k) hh K e f S A k :=
  Filter.Eventually.mono ok fun x cert ↦ C.ready_of_required hh K e f _ k x (limit _) room cert

theorem Checked.near (ok : Checked hh K e f S A k
    (fun i t ↦ Near C R i (ReadyAt k i t))) :
    Checked hh K e f S A k ((expand C R).CoversRequired k) :=
  ok.mono fun i t proof ↦ (covers_iff C R k i t).mpr proof

theorem Checked.target (ok : Checked hh K e f S A k
    (fun i t ↦ Possible k i t ∧ (extra i (least t.dag t.log i)).card ≤ R)) :
    Checked hh K e f S A k ((expand (target m q) R).CoversRequired k) :=
  ok.mono fun i t proof ↦ (covers_target R k i t).mpr proof

theorem Checked.all (ok : Checked hh K e f S A k
    (fun i t ↦ Possible k i t ∧ (retained (largest t.dag t.log q k (i.val+1))).card ≤ R)) :
    Checked hh K e f S A k ((expand (all m q) R).CoversRequired k) :=
  ok.mono fun i t proof ↦ (covers_all R k i t).mpr proof

theorem Checked.through (ok : Checked hh K e f S A k
    (fun i t ↦ Possible k i t ∧ (exceptions k i t).card ≤ R)) :
    Checked hh K e f S A k ((expand (through m q) R).CoversRequired k) :=
  ok.mono fun i t proof ↦ (covers_prefix R k i t).mpr proof

end Proofs.BeeKEM.Security.Live.Wide.Select.Neighborhood
