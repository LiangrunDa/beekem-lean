module

public import Proofs.BeeKEM.Security.SelectLevelsTies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def coincidence : ℝ≥0∞ :=
  (S.pairs.prod S.pairs) {p | p.1.1 = p.2.1}

theorem two_names {a b : Address m q h} (ne : a ≠ b) :
    MeasurePreserving (fun x : Draw P m q h ↦ (x.1 a,x.1 b))
      (draws S m q h) (S.pairs.prod S.pairs) := by
  let p := fun u ↦ u = a
  let _ : Fintype (Subtype p) := Subtype.fintype p
  let _ : Fintype {u // ¬p u} := Subtype.fintype (fun u ↦ ¬p u)
  let l := measurePreserving_eval (fun _ : Subtype p ↦ S.pairs) ⟨a,rfl⟩
  let r := measurePreserving_eval (fun _ : {u // ¬p u} ↦ S.pairs) ⟨b,ne.symm⟩
  have first : MeasurePreserving Prod.fst (draws S m q h) (namesLaw S m q h) :=
    measurePreserving_fst
  exact (l.prod r).comp ((measurePreserving_piEquivPiSubtypeProd
    (fun _ : Address m q h ↦ S.pairs) (· = a)).comp first)

variable [Countable P.PK] [MeasurableSingletonClass P.PK]

omit [MeasurableSpace P.DK] [MeasurableSpace P.Coins] in
theorem same_measurable :
    MeasurableSet {p : Batch.Pair P × Batch.Pair P | p.1.1 = p.2.1} :=
  measurableSet_eq_fun measurable_fst.fst measurable_snd.fst

theorem repeats_le (m q h : Nat) :
    repeats S m q h ≤ ↑(Wide.count m q h * Wide.count m q h) * coincidence S := by
  let D (c : Address m q h × Address m q h) :=
    {x : Draw P m q h | c.1 ≠ c.2 ∧ table x c.1 = table x c.2}
  have sub : {x : Draw P m q h | ¬ Function.Injective (table x)} ⊆ ⋃ c, D c := by
    intro x bad
    by_contra no
    exact bad fun u v eq ↦ by_contra fun ne ↦ no (Set.mem_iUnion.mpr ⟨(u,v),ne,eq⟩)
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Address m q h × Address m q h, coincidence S := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases eq : c.1 = c.2
      · simp only [D,eq,ne_eq,not_true_eq_false,false_and,Set.ofPred_false,measure_empty]
        exact bot_le
      refine (measure_mono (show D c ⊆ (fun x : Draw P m q h ↦ (x.1 c.1,x.1 c.2)) ⁻¹'
        {p | p.1.1 = p.2.1} from fun _ hit ↦ hit.2)).trans_eq ?_
      exact (two_names S eq).measure_preimage same_measurable.nullMeasurableSet
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_congr (code m q h),
        Fintype.card_fin,nsmul_eq_mul]

theorem coincidence_le {δ : ℝ≥0∞} (mass : ∀ u : P.PK, S.pairs {y | y.1 = u} ≤ δ) :
    coincidence S ≤ δ := by
  rw [coincidence,Measure.prod_apply same_measurable]
  refine (lintegral_mono (g := fun _ ↦ δ) ?_).trans_eq ?_
  · intro x
    simpa only [Set.preimage_ofPred_eq,eq_comm] using mass x.1
  simp

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
