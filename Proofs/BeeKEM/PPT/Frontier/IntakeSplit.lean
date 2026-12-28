module

public import Proofs.BeeKEM.PPT.Frontier.IntakeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Listing)

variable {P : Suite} {m n q h : Nat} {I : Type} [DecidableEq I] [Fintype I]
    (f : Selector P m q I)
    (hh : 0 < h) (k : Nat) (i : Wide.Slot q) (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)
    {L : Nat} (G : I → Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n)
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem axis_sum (pos : ∀ d, (G d).Positive) (unique : ∀ d, (G d).Unique) (bit : Bool) :
    axis f hh k i A S G K e F bit =
      ∑ d : I, (G d).axis hh k i K e F (restrict f d A) S bit := by
  let u (d : I) (x : Draw P m q h) (t : Transcript (User m)) :=
    f (Derived.tags x) (initial x) = d ∧ (G d).event hh k i x t
  have eq : (fun (x : Draw P m q h) t ↦
        (G (f (Derived.tags x) (initial x))).event hh k i x t) =
      (fun x t ↦ ∃ d, u d x t) := by
    funext x t
    exact propext ⟨fun hit ↦ ⟨_,rfl,hit⟩,by rintro ⟨d,rfl,hit⟩; exact hit⟩
  rw [axis,eq,Adaptive.axis_union hh K e F k A i S u
    (fun _ _ _ _ hd hd' ↦ hd.1.symm.trans hd'.1) bit]
  apply Finset.sum_congr rfl
  intro d _
  rw [(G d).axis_eq hh k i K e F (restrict f d A) S (unique d)]
  unfold Adaptive.axisRate
  congr 1
  ext w
  have ready : ((generate m q h hh K e).publicInputs w.1).initial = initial w.1 := rfl
  simp only [Set.mem_ofPred_eq, u, Groups.outcome, Screen.view, Data.derivedView,
    Public.Inputs.tree, ready, restrict]
  by_cases chosen : f (Derived.tags w.1) (initial w.1) = d
  · simp only [chosen, ite_true, true_and]
  rw [ite_eq_right chosen]
  refine iff_of_false (fun hit ↦ chosen hit.1) ?_
  rintro ⟨r,hit⟩
  exact Bool.false_ne_true (pos d r _ hit.1.1)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
