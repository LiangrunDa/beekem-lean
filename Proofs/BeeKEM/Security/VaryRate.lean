module

public import Proofs.BeeKEM.Security.VaryMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q)
    (enc : P.DK → Bits n) (pad : Bits n)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def prob (S : Sources P Unit) (s : Nat) (b : Bool) : ℝ :=
  (reserve S n m q h).real {w | full hh fill k A enc pad s b w = true}

def beginTree (x : Draw P m q h) :=
  ((clip (stage hh fill x 0)).tree (A (Derived.tags x)) k).fill (FlexEnd.value hh enc (raw x))

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem row_step {S : Sources P Unit} {K : Keys P} (v : Two.Consistent S K)
    (j : Slot q) (b : Bool) :
    prob hh fill k A enc pad S j.val b =
        (programs hh fill k A enc pad j b).prob (supply S n m q h) 0 ∧
    prob hh fill k A enc pad S (j.val+1) b =
        (programs hh fill k A enc pad j b).prob (supply S n m q h) h := by
  have each (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      prob hh fill k A enc pad S s b =
        (programs hh fill k A enc pad j b).prob (supply S n m q h) c := by
    let E := {w : Reserve P n m q h | full hh fill k A enc pad s b w = true}
    have pre : {x | (programs hh fill k A enc pad j b).run c x = true} =
        refreshAt K j ⁻¹' E := by
      ext x
      exact iff_of_eq (congrArg (· = true) (run_eq hh fill k A enc pad K j b x s c range now))
    rw [Flex.Delivery.prob, pre]
    exact ((refresh_preserving S v n m h j).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet).symm
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

theorem prob_first (S : Sources P Unit) (b : Bool) :
    prob hh fill k A enc pad S 0 b = (law (draws S m q h) (uniform n)).real
      (Position.stage (beginTree hh fill k A enc) (Game.Accept k true) (if b then 0 else q+1)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := if b then 0 else q+1
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    verdict k ((beginTree hh fill k A enc w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have first : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (beginTree hh fill k A enc) (Game.Accept k true) cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by unfold cut; split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [Position.stage, E, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq,
      same]
    exact (verdict_iff k _).symm
  have pre' : {w | full hh fill k A enc pad 0 b w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : matrix w.1.1.1 w.2 0 = raw w.1.1.1 := by
      funext i
      rw [matrix, ite_eq_right (Nat.not_lt_zero _)]
    simp only [full, evaluate, FlexEnd.run, zero,
      E, cut, beginTree, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [prob, pre', pre]
  exact ((first.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

end Proofs.BeeKEM.Security.Live.Wide.Varying
