module

public import Proofs.BeeKEM.Security.WideDelivery

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (S : Sources P Unit)

noncomputable def rates (q : Nat) (i : Slot q) (start : Nat) (b : Bool) : ℝ :=
  (sideLaw S n m q h).real {w | accept hh e fill k A i start b w = true}

variable {S} {K : Keys P}

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem step (v : Two.Consistent S K) (i j : Slot q) (lt : j < i) (b : Bool) :
    rates hh e fill k A S q i j.val b =
        (program hh e fill k A i j b).prob (source S n m q h) 0 true ∧
    rates hh e fill k A S q i (j.val+1) b =
        (program hh e fill k A i j b).prob (source S n m q h) h true := by
  have each (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      rates hh e fill k A S q i s b =
        (program hh e fill k A i j b).prob (source S n m q h) c true := by
    let E := {w | accept hh e fill k A i s b w = true}
    have pre : {x | (program hh e fill k A i j b).run c true x = true} =
        scene K j false ⁻¹' E := by
      ext x
      exact iff_of_eq (congrArg (· = true) (earlier hh e fill k A K i j x lt.ne b range now))
    rw [Batch.Pool.Delivery.prob, pre]
    exact ((scene_preserving S v n m h j false).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet).symm
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

theorem last (v : Two.Consistent S K) (i : Slot q) (b : Bool) :
    rates hh e fill k A S q i i.val b =
      (program hh e fill k A i i true).prob (source S n m q h) 0 b := by
  let E := {w | accept hh e fill k A i i.val b w = true}
  have pre : {x | (program hh e fill k A i i true).run 0 b x = true} =
      scene K i true ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (diagonal hh e fill k A K i x b))
  rw [Batch.Pool.Delivery.prob, pre]
  exact ((scene_preserving S v n m h i true).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).symm

end Proofs.BeeKEM.Security.Live.Wide
