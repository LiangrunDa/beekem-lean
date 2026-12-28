module

public import Scratch.BeeKEMPPT.LendBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Lend

open Neighborhood (Coord Sub value)
open Copies (Bank bank)

variable {P : Suite} {n m q h : Nat}

open scoped ENNReal

variable (F : Mask m q) (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Family P n m q) (pad : Bits n) (i : Wide.Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

def firstTree (x : Draw P m q h) : ReadTree (Bits n) (Transcript (User m)) :=
  Levels.firstTree M hh g fill k (A (funds F hh fill x)) pad x

theorem first (b : Bool) :
    prob F M test hh g fill k A pad i b S 0 = (law (draws S m q h) (uniform n)).real
      (Position.stage (firstTree F M hh g fill k A pad) (fun t ↦ test t = true)
        (FlexEnd.At.cut i b)) := by
  let μ := draws S m q h
  let t := Position.block (uniform n) (q+1)
  let cut := FlexEnd.At.cut i b
  let E := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    test ((firstTree F M hh g fill k A pad w.1).eval (ReadTree.cut cut
      (Position.extend w.2 pad))) = true}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod t) := measurePreserving_fst
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have pre : Position.stage (firstTree F M hh g fill k A pad) (fun t ↦ test t = true) cut =
      Prod.map id (Position.restrict (q+1)) ⁻¹' E := by
    ext w
    have le : cut ≤ q+1 := by
      have := i.isLt
      unfold cut FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut cut (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut cut w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [Position.stage, E, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map, id_eq, same]
  have pre' : {w | full F M test hh g fill k A pad i b 0 w = true} =
      (Prod.fst ∘ Prod.fst) ⁻¹' E := by
    ext w
    have zero : Levels.matrix g M w.1.1.1 w.2 0 = raw g w.1.1.1 := by
      funext j l
      simp [Levels.matrix]
    simp only [full, Levels.full, zero, E, cut, Levels.execute, firstTree, Levels.firstTree, Set.mem_ofPred_eq, Set.mem_preimage,
      Function.comp_apply]
  rw [prob, pre', pre]
  exact ((fst.comp drop).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).trans
    (read.measureReal_preimage (Set.to_countable E).measurableSet.nullMeasurableSet).symm

variable (s : Nat)

def endEvent (b : Bool) : Set (Draw P m q h × FlexBits.World n q h) :=
  {w | w ∈ Levels.endEvent M test hh g fill k (A (funds F hh fill w.1)) pad i s b}

theorem prob_end (b : Bool) :
    prob F M test hh g fill k A pad i b S s = ((draws S m q h).prod
      (FlexBits.worlds n q h)).real (endEvent F M test hh g fill k A pad i s b) := by
  let E := endEvent F M test hh g fill k A pad i s b
  have pre : {w | full F M test hh g fill k A pad i b s w = true} =
      (fun w : Plain.Reserve P n m q h ↦ (w.1.1.1, w.2, w.1.1.2)) ⁻¹' E := rfl
  rw [prob, pre]
  exact (Plain.project_last S n m q h).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem last (past : i.val < s) (deep : h ≤ M.keep i)
    (limit : ∀ u t, Game.QueryBound (A u t) (q+1)) :
    prob F M test hh g fill k A pad i true S s = prob F M test hh g fill k A pad i false S s := by
  rw [prob_end, prob_end, measureReal_def, measureReal_def]
  apply congrArg ENNReal.toReal
  rw [Measure.prod_apply (Set.to_countable (endEvent F M test hh g fill k A pad i s true)).measurableSet,
    Measure.prod_apply (Set.to_countable (endEvent F M test hh g fill k A pad i s false)).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ (fun x ↦ end_at M test hh g fill k
    (A (funds F hh fill x)) pad i s past deep (limit _) x))

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
