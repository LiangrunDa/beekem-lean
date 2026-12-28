module

public import Proofs.BeeKEM.PPT.Frontier.NoticeSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups)
open Live.Wide.Select.Levels.Online.Adaptive (axisRate)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}
    (hh : 0 < h) (k : Nat) (i : Wide.Slot q)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

local notation "ν" => law (draws S m q h) (uniform n)
local notation "tr" => Groups.outcome hh K e f k A i
local notation "rate" => axisRate hh K e f k A i S
local notation "slice" => Screen.slice (generate m q h hh K e) f
  (fun x ↦ A (Derived.tags x)) k (draws S m q h) i.val

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem subtract_missed (p : Draw P m q h → Transcript (User m) → Prop) (b : Bool) :
    slice b - rate (fun x t ↦ Screen.Accept k i.val t ∧ ¬p x t) b =
      rate (fun x t ↦ Screen.Accept k i.val t ∧ p x t) b := by
  let X := {w : Groups.Trial P n m q h | Screen.Accept k i.val (tr b w)}
  let Y := {w : Groups.Trial P n m q h | Screen.Accept k i.val (tr b w) ∧ ¬p w.1 (tr b w)}
  have sub : Y ⊆ X := fun _ w ↦ w.1
  have meas : MeasurableSet Y := by
    apply Past.measurableSet (j := FlexEnd.At.cut i b)
    intro x y same
    simp only [Y,Set.mem_ofPred_eq,Groups.outcome,same.1,ReadTree.cut_prefix same.2]
  change (ν).real X - (ν).real Y = _
  rw [← measureReal_sdiff sub meas]
  apply congrArg (Measure.real _)
  ext w
  simp only [X,Y,Set.mem_sdiff,Set.mem_ofPred_eq]
  tauto

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Notice
