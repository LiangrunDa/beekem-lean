module

public import Proofs.BeeKEM.Security.FocusStep
public import Proofs.BeeKEM.Security.LotteryStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Focus

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery

variable {P : Suite} {n m q h k L d M : Nat}

section

variable (J : Tables m q k L M) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

def Qualified (A : Player P n m) (x : Draw P m q h) : Prop :=
  let D := generate m q h hh K e
  ∀ (i : Slot q) (r : Fin L) y,
    let mask := (J i).mask i r
    accept (plan (J i) r).part k i 1 (Public.visible ((D.derived f).game.run A k (fun _ ↦ false) (x,y))) →
        Gate.Passed (check mask (table x)) (D.derivedFinal f A k (fun _ ↦ false) (x,y)) ∧
      Screen.Listed (known (book mask x)) (Archive.snapshots D k (x,y) (fun _ ↦ false)
        (D.adapt f k x (fun _ ↦ false) A))

section Law

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def Covered (S : Sources P Unit) (A : Derived.Tagged P n m q) : Prop :=
  ∀ᵐ x ∂draws S m q h, Qualified J hh K e f (A (Derived.tags x)) x

end Law

end

variable (J : Tables m q k L M) (hh : 0 < h)

variable (g : MapKey P n) (fill : P.SK)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (r : Fin L)

section

variable {K : Keys P} {x : Draw P m q h} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (go : Matches g e f) (v : Valid K x)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include go v limit room in
theorem replay_iff
    (ready : Qualified J hh K e f (A (Derived.tags x)) (recoinAll ((J i).mask i r).allow x))
    (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let z := recoinAll ((J i).mask i r).allow x
    let view := D.derivedView f (fun y ↦ A (Derived.tags y)) k z
    accept (plan (J i) r).part k i 1 (view.eval p) ↔ accept (plan (J i) r).part k i 1 ((firstTree (plan (J i) r) hh g fill k A pad i 1 x).eval p) := by
  intro D z view
  have eq := firstTree_eq (plan (J i) r) hh g fill k A pad i 1 go v limit room
  dsimp only at eq
  rw [← eq]
  exact Gate.view_both_iff (check ((J i).mask i r) (table x)) (known (book ((J i).mask i r) x))
    D f k (A (Derived.tags x)) z (accept (plan (J i) r).part k i 1) (fun _ ht ↦ ht.1.1.2)
    (fun y score ↦ (ready i r y score).1)
    (fun y score ↦ (ready i r y score).2) p

end

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {S : Sources P Unit} {J hh A g} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (go : Matches g e f) (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (scope : Covered J hh K e f S A)

include go v limit room scope

theorem slice_eq (b : Bool) :
    let D := generate m q h hh K e
    slice D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) (plan (J i) r).part i 1 b =
      prob (plan (J i) r) hh g fill k A pad i 1 S 0 b := by
  intro D
  let mask := (J i).mask i r
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have change := recoinAll_preserving S (mask.allow (h := h))
  have keep : MeasurePreserving (Prod.map (recoinAll mask.allow) id) ν ν :=
    change.prod (MeasurePreserving.id _)
  rw [Select.first, slice, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and
    (change.quasiMeasurePreserving.ae scope))).mono fun ω ht ↦ ?_
  exact replay_iff J hh g fill A pad i r go ht.1 limit room ht.2
    (ReadTree.cut (FlexEnd.At.cut i b) ω.2)

theorem start :
    let D := generate m q h hh K e
    (M : ℝ) * (diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) -
      rest (checks J) D f (fun x ↦ A (Derived.tags x)) k (draws S m q h)) =
      ∑ j : Slot q, ∑ a, diff (prob (plan (J j) a) hh g fill k A pad j 1 S 0) := by
  intro D
  refine (weighted D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) J
    (fun x ↦ limit (Derived.tags x))).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ congrArg diff ?_
  exact funext (slice_eq fill pad j a go v limit room scope)

end Proofs.BeeKEM.Security.Live.Wide.Select.Focus
