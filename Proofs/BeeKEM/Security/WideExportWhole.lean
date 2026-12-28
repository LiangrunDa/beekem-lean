module

public import Proofs.BeeKEM.Security.WideExport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Tagged P n m q)
    (enc : P.DK → Bits n)

def full (start : Nat) (b : Bool) (w : Side P n m q h) : Bool :=
  total k (A (tags w.1.1)) (stage hh fill w.1.1 start) w.1.2 (e fill) (output enc w.1.1) b

def accept (i : Slot q) (start : Nat) (b : Bool) (w : Side P n m q h) : Bool :=
  let x := w.1.1
  score k (A (tags x)) (stage hh fill x start) i w.1.2 (e fill)
    (if b then output enc x i else w.2) (output enc x)

def decision (start : Nat) (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  ((stage hh fill x start).tree (A (tags x)) k).fill (outputs (output enc x))

theorem decision_once (s : Nat) (x : Draw P m q h) :
    (decision hh fill k A enc s x).Once (fun _ ↦ True) :=
  (stage hh fill x s).tree_once (A (tags x)) k _

theorem decision_event (queries : ∀ t, Game.QueryBound (A t) (q+1)) (s : Nat)
    (i : Slot q) (b : Bool) :
    {w : Side P n m q h | accept hh e fill k A enc i s b w = true} =
      Position.single (decision hh fill k A enc s) (Game.Accept k true) (q+1) i.val b := by
  ext w
  exact observe_position k (A (tags w.1.1)) (stage hh fill w.1.1 s) i w.1.2 (e fill) w.2
    (output enc w.1.1) ((stage hh fill w.1.1 s).tree_all k (queries _))
    (decision_once hh fill k A enc s w.1.1) b

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def rates (i : Slot q) (start : Nat) (b : Bool) : ℝ :=
  (sideLaw S n m q h).real {w | accept hh e fill k A enc i start b w = true}

noncomputable def prob (s : Nat) (b : Bool) : ℝ :=
  (sideLaw S n m q h).real {w | full hh e fill k A enc s b w = true}

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem prob_stage (s : Nat) (b : Bool) :
    prob hh e fill k A enc S s b = (law (draws S m q h) (uniform n)).real
      (Position.stage (decision hh fill k A enc s) (Game.Accept k true) (if b then 0 else q+1)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := if b then 0 else q+1
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    total k (A (tags w.1)) (stage hh fill w.1 s) w.2 (e fill) (output enc w.1) b = true}
  have first : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) :=
    measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (decision hh fill k A enc s) (Game.Accept k true) cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by unfold cut; split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) (e fill)) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    change Game.Accept k true ((decision hh fill k A enc s w.1).eval (ReadTree.cut cut w.2)) ↔
      verdict k ((decision hh fill k A enc s w.1).eval
        (ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) (e fill)))) = true
    rw [same]
    exact (verdict_iff k _).symm
  rw [prob, pre]
  exact (first.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem prob_sum (queries : ∀ t, Game.QueryBound (A t) (q+1)) (s : Nat) :
    diff (prob hh e fill k A enc S s) = ∑ i : Slot q, diff (rates hh e fill k A enc S i s) := by
  rw [diff, prob_stage, prob_stage]
  have eq := Position.sum (Game.Accept k true) (decision_once hh fill k A enc s)
    (law (draws S m q h) (uniform n)) (q+1)
  rw [← Fin.sum_univ_eq_sum_range] at eq
  refine eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [diff, rates, rates, decision_event hh e fill k A enc queries, decision_event hh e fill k A enc queries,
    Position.single_eq _ _ _ _ i.isLt.le, Position.single_eq _ _ _ _ i.isLt.le]

end Proofs.BeeKEM.Security.Live.Wide.Derived
