module

public import Proofs.BeeKEM.Security.WideExportLine
public import Proofs.BeeKEM.Security.ExportBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Tagged P n m q)
    (enc : P.DK → Bits n)

def rootTest : Linear.Roots P (Side P n m q h) n h (count m q h) (q+1) :=
  fun i ↦ {
    encode := e
    fill := fill
    observe := fun pool side aux _ vs z ↦
      let t := Function.update (tags side.1.1) i aux
      score k (A t) (terminalMachine hh fill i pool side.1.1 vs) i side.1.2 (e fill) z
        (output enc side.1.1) }

variable (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem terminal_run (b : Bool) :
    Export.derived (rootTest hh e fill k A enc i) enc b x =
      accept hh e fill k A enc i (q+1) b (scene K i true x) := by
  let z := if b then enc (P.share x.1.1.1.1.1 x.1.1.1.1.2.2) else x.1.1.1.2
  change score k (A (Function.update (tags x.1.1.2.1.1) i x.1.1.1.1.1))
    (terminalMachine hh fill i x.2 x.1.1.2.1.1 (given fill x h))
    i x.1.1.2.1.2 (e fill) z (output enc x.1.1.2.1.1) = _
  rw [terminal_eq hh fill K, tags_eq K]
  simp only [accept, scene, output_now, ↓reduceIte]
  exact score_congr k _ i _ _ _ _ fun _ ne ↦ (output_else enc K i x ne).symm

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {K} {S : Sources P Unit}

theorem terminal_prob (v : Two.Consistent S K) (b : Bool) :
    rates hh e fill k A enc S i (q+1) b =
      Export.derivedProb (rootTest hh e fill k A enc i) (source S n m q h) enc b := by
  let E := {w | accept hh e fill k A enc i (q+1) b w = true}
  have pre : {x | Export.derived (rootTest hh e fill k A enc i) enc b x = true} =
      scene K i true ⁻¹' E := by
    ext x
    exact iff_of_eq (congrArg (· = true) (terminal_run hh e fill k A enc K i x b))
  rw [Export.derivedProb, pre]
  exact ((scene_preserving S v n m h i true).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).symm

theorem terminal_sum (v : Two.Consistent S K) (queries : ∀ t, Game.QueryBound (A t) (q+1)) :
    diff (prob hh e fill k A enc S (q+1)) =
      ∑ i : Slot q, diff (Export.derivedProb (rootTest hh e fill k A enc i)
        (source S n m q h) enc) := by
  rw [prob_sum hh e fill k A enc S queries]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg diff (funext (terminal_prob hh e fill k A enc j v))

end Proofs.BeeKEM.Security.Live.Wide.Derived
