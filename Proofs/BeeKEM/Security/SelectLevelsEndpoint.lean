module

public import Proofs.BeeKEM.Security.SelectLevelsScanAll
public import Proofs.BeeKEM.Security.CommonMassEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single

namespace Endpoint

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) (d : Target.Choice m q)
    (p : Ω → Transcript (User m) → Prop) (b : Bool)

def actual : Set (Coins Ω (Bits n)) :=
  {ω | p ω.1 (Public.visible ((D.derived f).game.run (B ω.1) k (fun _ ↦ b) ω))}

def switched : Set (Coins Ω (Bits n)) :=
  {ω | p ω.1 (Screen.view D f k (B ω.1) ω.1 (ReadTree.cut (FlexEnd.At.cut d.2.2.1 b) ω.2))}

variable (before : ∀ x, Target.Before d (B x))

include before in
theorem off (x : Ω) (t : Nat → Bits n) (j : Nat) (ne : j ≠ d.2.2.1.val) :
    Screen.view D f k (B x) x (ReadTree.cut j t) =
      Screen.view D f k (B x) x (ReadTree.cut (j+1) t) := by
  by_contra changeAt
  obtain ⟨u,c,ask,_⟩ := D.derived_changed f k (B x) x j t changeAt true
  obtain ⟨y,eq,_⟩ := Screen.simulate (fun _ ↦ true) D f k (B x) x (ReadTree.cut j t)
  change Query.challenge u c (j+1) ∈ (Screen.view D f k (B x) x (ReadTree.cut j t)).log at ask
  rw [eq] at ask
  exact ne (Nat.succ.inj (((before x).run D f k (x,y) (fun _ ↦ false)).index ask).2.2)

include before in
theorem between (x : Ω) (t : Nat → Bits n) {a j : Nat} (le : a ≤ j)
    (absent : ∀ l, a ≤ l → l < j → l ≠ d.2.2.1.val) :
    Screen.view D f k (B x) x (ReadTree.cut a t) =
      Screen.view D f k (B x) x (ReadTree.cut j t) := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ u au ih =>
    exact (ih fun l al lt ↦ absent l al (lt.trans (Nat.lt_succ_self _))).trans
      (off D f B k d before x t u (absent u au (Nat.lt_succ_self _)))

include before in
theorem at_cut (x : Ω) (t : Nat → Bits n) :
    Screen.view D f k (B x) x (ReadTree.cut (Common.cut q b) t) =
      Screen.view D f k (B x) x (ReadTree.cut (FlexEnd.At.cut d.2.2.1 b) t) := by
  cases b
  · exact (between D f B k d before x t (a := d.2.2.1.val+1) (j := q+1)
      d.2.2.1.isLt (fun _ le _ ↦ Nat.ne_of_gt le)).symm
  exact between D f B k d before x t (a := 0) (j := d.2.2.1.val) (Nat.zero_le _)
    (fun _ _ lt ↦ lt.ne)

variable (limit : ∀ x, Game.QueryBound (B x) (q+1))

include before limit in
theorem section_eq (x : Ω) :
    FreshTape.series (uniform n) (Prod.mk x ⁻¹' actual D f B k p b) =
      FreshTape.series (uniform n) (Prod.mk x ⁻¹' switched D f B k d p b) := by
  change FreshTape.series (uniform n) (Prod.mk x ⁻¹' Common.Mass.event D f B k (p x) b) = _
  cases b
  · rw [Common.Mass.ideal]
    congr 1
    ext t
    simp only [switched,Set.mem_preimage,Set.mem_ofPred_eq,← at_cut D f B k d false before]
    exact Iff.of_eq (congrArg (p x) (((D.publicInputs x).tree_bounded k (limit x)
      (fun u ↦ f x u.op (D.rootOutput x u))).last t).symm)
  rw [Common.Mass.first]
  congr 1
  ext t
  simp only [switched,Position.stage,Set.mem_preimage,Set.mem_ofPred_eq,
    ← at_cut D f B k d true before]
  rfl

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)

theorem measurable : MeasurableSet (actual D f B k p b) := by
  apply FreshTape.sections
  intro x
  exact (Common.Mass.measurable D f B k (p x) b).preimage (measurable_const.prodMk measurable_id)

theorem switched_measurable : MeasurableSet (switched D f B k d p b) := by
  apply Past.measurableSet (j := FlexEnd.At.cut d.2.2.1 b)
  intro x y eq
  simp only [switched,Set.mem_ofPred_eq,eq.1,ReadTree.cut_prefix eq.2]

include before limit in
theorem law_eq :
    law μ (uniform n) (actual D f B k p b) = law μ (uniform n) (switched D f B k d p b) := by
  rw [law,Measure.prod_apply (measurable D f B k p b),
    Measure.prod_apply (switched_measurable D f B k d p b)]
  exact lintegral_congr_ae (ae_of_all _ (section_eq D f B k d p b before limit))

end Endpoint

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
