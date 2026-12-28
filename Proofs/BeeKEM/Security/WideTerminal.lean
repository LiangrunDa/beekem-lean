module

public import Proofs.BeeKEM.Security.WideLine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)

def terminalMachine (i : Slot q) (pool : Index m q h → P.PK) (side : Draw P m q h)
    (vs : Fin h → Version P) : Public.Inputs (User m) P :=
  let tab := rebuild i side pool vs
  machine hh tab fun s ↦ if s = i then vs
    else emit fill (root side s) (allKeys tab) (cells tab side s) h

def rootTest (q : Nat) : Linear.Roots P (Side P n m q h) n h (count m q h) (q+1) :=
  fun i ↦ {
    encode := e
    fill := fill
    observe := fun pool side _ _ vs z ↦
      score k A (terminalMachine hh fill i pool side.1.1 vs) i side.1.2 (e fill) z
        (values e side.1.1) }

variable (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem terminal_eq :
    terminalMachine hh fill i x.2 x.1.1.2.1.1 (given fill x h) =
      stage hh fill (world K i x) (q+1) := by
  simp only [terminalMachine, rebuild_eq K i x, stage, machine]
  congr 1
  funext u op t
  generalize Repeated.slot q op = s
  split
  · rename_i eq
    subst s
    exact packet_eq hh K fill i x (q+1) h (ite_eq_left i.isLt).symm u t
  · rename_i ne
    have same : emit fill (root x.1.1.2.1.1 s) (allKeys (table (world K i x)))
        (cells (table (world K i x)) x.1.1.2.1.1 s) h = bulk fill (world K i x) (q+1) s := by
      rw [bulk, ite_eq_left s.isLt, root, root, row_else K i x ne]
      apply emit_filled
      · exact fun _ ↦ rfl
      · intro l
        simp only [cells, row_else K i x ne]
    rw [same]

theorem terminal_run (b : Bool) :
    (rootTest hh e fill k A q i).run h b x =
      accept hh e fill k A i (q+1) b (scene K i true x) := by
  let z := if b then e x.1.1.1.1.2.2 else x.1.1.1.2
  change score k A (terminalMachine hh fill i x.2 x.1.1.2.1.1 (given fill x h))
    i x.1.1.2.1.2 (e fill) z (values e x.1.1.2.1.1) = _
  rw [terminal_eq hh fill K]
  simp only [accept, scene, values_now, ↓reduceIte]
  exact score_congr k A i _ _ _ _ fun _ ne ↦ (values_else e K i x ne).symm

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {K} {S : Sources P Unit}

theorem terminal_prob (v : Two.Consistent S K) (b : Bool) :
    rates hh e fill k A S q i (q+1) b =
      (rootTest hh e fill k A q i).output (source S n m q h) b := by
  let E := {w | accept hh e fill k A i (q+1) b w = true}
  have pre : {x | (rootTest hh e fill k A q i).run h b x = true} =
      scene K i true ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (terminal_run hh e fill k A K i x b))
  rw [← Batch.Pool.Delivery.last, Batch.Pool.Delivery.prob, pre]
  exact ((scene_preserving S v n m h i true).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem terminal_sum (v : Two.Consistent S K) (queries : Game.QueryBound A (q+1)) :
    diff (prob hh e fill k A S q (q+1)) =
      ∑ i : Slot q, diff ((rootTest hh e fill k A q i).output (source S n m q h)) := by
  rw [prob_sum hh e fill k A S queries]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg diff (funext (terminal_prob hh e fill k A j v))

end Proofs.BeeKEM.Security.Live.Wide
