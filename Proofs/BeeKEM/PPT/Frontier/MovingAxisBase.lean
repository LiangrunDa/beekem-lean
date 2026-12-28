module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h L : Nat}

section

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def axisRate (event : Draw P m q h → Transcript (User m) → Prop) (b : Bool) :=
  (law (draws S m q h) (uniform n)).real {w | event w.1 (Groups.outcome hh K e f k A i b w)}

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem axis_union {I : Type} [Fintype I] (u : I → Draw P m q h → Transcript (User m) → Prop)
    (unique : ∀ x t r s, u r x t → u s x t → r = s) (b : Bool) :
    axisRate hh K e f k A i S (fun x t ↦ ∃ r, u r x t) b =
      ∑ r, axisRate hh K e f k A i S (u r) b := by
  let events (r : I) := {w : Groups.Trial P n m q h | u r w.1 (Groups.outcome hh K e f k A i b w)}
  have eq : {w | ∃ r, u r w.1 (Groups.outcome hh K e f k A i b w)} = ⋃ r, events r := by
    ext w
    rw [Set.mem_iUnion]
    rfl
  have apart : Pairwise (Function.onFun Disjoint events) :=
    fun _ _ ne ↦ Set.disjoint_left.mpr fun w l r ↦ ne (unique w.1 _ _ _ l r)
  unfold axisRate
  rw [eq]
  apply measureReal_iUnion_fintype apart
  intro r
  apply Past.measurableSet (j := FlexEnd.At.cut i b)
  intro x y same
  simp only [events, Set.mem_ofPred_eq, Groups.outcome, same.1, ReadTree.cut_prefix same.2]

end

variable (G : Listing m q L) (hh : 0 < h) (k : Nat) (i : Slot q)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

noncomputable def Listing.axis (b : Bool) :=
  ∑ r, axisRate hh K e f k A i S (retained (G.policy r) (G.test r) hh k i) b

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem Listing.axis_eq (unique : G.Unique) :
    G.axis hh k i K e f A S = axisRate hh K e f k A i S (G.event hh k i) := by
  funext b
  exact (axis_union hh K e f k A i S (fun r ↦ retained (G.policy r) (G.test r) hh k i)
    (fun _ t r s l u ↦ unique t r s l.1.1 u.1.1) b).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive
