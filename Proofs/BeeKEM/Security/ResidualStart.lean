module

public import Proofs.BeeKEM.Security.ResidualReady

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

variable (F : Plan m q L) (ok : Rule m) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (r : Fin L)

section

variable {K : Keys P} {x : Draw P m q h} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (go : Matches g e f) (v : Valid K x)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include go v limit room in
theorem replay_iff
    (ready : Qualified F ok hh K e f (A (Derived.tags x)) k (recoinAll (F.mask i r).allow x))
    (p : ReadTree.Policy (Bits n)) :
    let D := generate m q h hh K e
    let z := recoinAll (F.mask i r).allow x
    let view := D.derivedView f (fun y ↦ A (Derived.tags y)) k z
    accept (splitPlan F ok).part k i r.succ (view.eval p) ↔ accept (splitPlan F ok).part k i r.succ ((firstTree (splitPlan F ok) hh g fill k A pad i r.succ x).eval p) := by
  intro D z view
  have eq := firstTree_eq (splitPlan F ok) hh g fill k A pad i r.succ go v limit room
  dsimp only at eq
  rw [← eq]
  exact Gate.view_both_iff (check (F.mask i r) (table x)) (known (book (F.mask i r) x))
    D f k (A (Derived.tags x)) z (accept (splitPlan F ok).part k i r.succ) (fun _ ht ↦ ht.1.1.2)
    (fun y score ↦ (ready i r y ((succ F ok k i r _).mp score).1 ((succ F ok k i r _).mp score).2).1)
    (fun y score ↦ (ready i r y ((succ F ok k i r _).mp score).1 ((succ F ok k i r _).mp score).2).2) p

end

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {S : Sources P Unit} {F ok hh A k g} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} (go : Matches g e f) (v : Two.Consistent S K)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (scope : Covered F ok hh K e f S A k)

include go v limit room scope

theorem slice_eq (b : Bool) :
    let D := generate m q h hh K e
    slice D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) (splitPlan F ok).part i r.succ b =
      prob (splitPlan F ok) hh g fill k A pad i r.succ S 0 b := by
  intro D
  let M := F.mask i r
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have fst : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have change := recoinAll_preserving S (M.allow (h := h))
  have keep : MeasurePreserving (Prod.map (recoinAll M.allow) id) ν ν :=
    change.prod (MeasurePreserving.id _)
  rw [Select.first, slice, ← keep.measureReal_preimage (Position.stage_past _ _ _).measurableSet.nullMeasurableSet]
  apply measureReal_congr
  refine (fst.quasiMeasurePreserving.ae ((valid S m q h v).and
    (change.quasiMeasurePreserving.ae scope))).mono fun ω ht ↦ ?_
  exact replay_iff F ok hh g fill k A pad i r go ht.1 limit room ht.2
    (ReadTree.cut (FlexEnd.At.cut i b) ω.2)

theorem start :
    let D := generate m q h hh K e
    diff (fun b ↦ (law (draws S m q h) (uniform n)).real
      (D.derivedEvent f (fun x ↦ A (Derived.tags x)) k b)) =
      diff (rate ok D f (fun x ↦ A (Derived.tags x)) k (draws S m q h)) +
      ∑ j : Slot q, ∑ a : Fin L, diff (prob (splitPlan F ok) hh g fill k A pad j a.succ S 0) := by
  intro D
  refine (Residual.sum F ok D f (fun x ↦ A (Derived.tags x)) k (draws S m q h)
    (fun x ↦ limit (Derived.tags x))).trans ?_
  refine congrArg (diff (rate ok D f (fun x ↦ A (Derived.tags x)) k (draws S m q h)) + ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ congrArg diff ?_
  exact funext (slice_eq fill pad j a go v limit room scope)

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
