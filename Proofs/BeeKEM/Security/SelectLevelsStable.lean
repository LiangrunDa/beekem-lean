module

public import Proofs.BeeKEM.Security.SelectLevelsAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def state (x : Draw P m q h) (y : Nat → Bits n) : BeeKEM.Sample (User m) P :=
  (generate m q h hh K e).derivedFinal f (A (Derived.tags x)) k (fun _ ↦ false) (x,y)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

local notation "tr" => transcript hh K e f k A
local notation "st" => state hh K e f k A

def Reviewed : Prop :=
  ∀ x y, draws S m q h {x} ≠ 0 → Screen.Accept k i.val (tr x y) →
    Lineage.Review (st x y) (i.val+1) (tr x y).log k

def Stable : Prop :=
  ∀ x y, draws S m q h {x} ≠ 0 → Screen.Accept k i.val (tr x y) →
  ∀ x' y', draws S m q h {x'} ≠ 0 → Screen.Accept k i.val (tr x' y') →
    part i (tr x y) = part i (tr x' y') →
    Lineage.plan q hh (st x y) (i.val+1) = Lineage.plan q hh (st x' y') (i.val+1)

variable {part hh K e f k A i S}
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
include limit room

theorem Reviewed.compatible (check : Reviewed hh K e f k A i S)
    (same : Stable part hh K e f k A i S) : Compatible part hh K e f k A i S := by
  intro r
  rw [← Evidence.common_inputs hh (row_allowed part hh K e f k A i S r),
    Evidence.common_iff hh]
  by_cases ne : (reached part hh K e f k A i S r).Nonempty
  · obtain ⟨_,x,y,mass,hit,label,rfl⟩ := ne
    refine ⟨Lineage.plan q hh (st x y) (i.val+1),?_,?_⟩
    · simpa only [slot_number] using (Lineage.top q hh (st x y) (i.val+1)).ge
    rintro _ ⟨x',y',mass',hit',label',rfl⟩
    rw [same x y mass hit x' y' mass' hit' (label.trans label'.symm)]
    exact (Lineage.plan_iff_review hh K e f k x' y' (fun _ ↦ false) (A (Derived.tags x')) i
      (limit _) room hit').mpr (check _ _ mass' hit')
  exact ⟨⟨fun _ ↦ false,fun _ ↦ h⟩,le_rfl,fun E mem ↦ (ne ⟨E,mem⟩).elim⟩

theorem Compatible.reviewed (fit : Compatible part hh K e f k A i S)
    (distinct : ∀ x, draws S m q h {x} ≠ 0 → Function.Injective (table x)) :
    Reviewed hh K e f k A i S := by
  intro x y mass hit
  have all := fit (part i (tr x y))
  rw [← Evidence.common_inputs hh (row_allowed part hh K e f k A i S _),
    Evidence.common_iff hh] at all
  obtain ⟨M,deep,ok⟩ := all
  have yes := ok _ ⟨x,y,mass,hit,rfl,rfl⟩
  obtain ⟨src,free⟩ := (Evidence.actual_valid hh K e f k x y (fun _ ↦ false)
    (A (Derived.tags x)) (limit _) room (HeaderLog.equalities_faithful (table x))).mp yes
  apply (Lineage.full_iff_review hh K e f k x y (fun _ ↦ false) (A (Derived.tags x))
    i (limit _) room hit (distinct x mass)).mp
  apply (Lineage.full_iff_possible hh K e f k x y (fun _ ↦ false) (A (Derived.tags x))
    i (limit _) room hit.2.2).mpr
  exact ⟨M,by rwa [slot_number],src,free⟩

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
