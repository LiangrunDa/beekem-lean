module

public import Proofs.BeeKEM.Security.SelectLevelsItems

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def failure (r : Fin L) (p : Evidence m q h → Prop) : Set (Trial P n m q h) :=
  {x | ∃ b, let t := outcome hh K e f k A i b x
            Screen.Accept k i.val t ∧ part i t = r ∧
            ¬ p (Evidence.observe k t (HeaderLog.equalities (table x.1)))}

def itemFailure (a : Bits (Advice.width m h L i)) (c : Fin L × Criterion.Item m i) :
    Set (Trial P n m q h) :=
  failure part hh K e f k A i c.1 (Criterion.test i ((install part h i a).profile c.1) c.2)

theorem install_trim (a : Bits (Advice.width m h L i)) (r : Fin L) :
    Evidence.trim h i ((install part h i a).profile r) = (install part h i a).profile r := by
  simp only [Evidence.trim,install,Advice.decode]
  congr 1
  funext j
  by_cases eq : j = i
  · subst j
    simp
  simp only [eq,↓reduceIte]
  split
  · apply min_eq_left
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  · rfl

theorem item_union (a : Bits (Advice.width m h L i)) :
    (clear part hh K e f k A i a)ᶜ = ⋃ c, itemFailure part hh K e f k A i a c := by
  ext x
  rw [Set.mem_compl_iff,mem_clear,Set.mem_iUnion]
  constructor
  · intro bad
    by_contra no
    apply bad
    intro b t hit
    rw [← install_trim part i a (part i t)]
    apply Criterion.trim_of_tests
    intro c
    exact Classical.byContradiction fun fail ↦ no ⟨(part i t,c),b,hit,rfl,fail⟩
  rintro ⟨⟨r,c⟩,b,hit,eq,fail⟩ good
  dsimp only at eq
  subst r
  exact fail (Criterion.test_of_valid (good b hit) i c)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

local notation "W" => Advice.width m h L i
local notation "μ" => law (draws S m q h) (uniform n)
local notation "Y" => survey part hh K e f k A i S

theorem failure_measurable (r : Fin L) (p : Evidence m q h → Prop) :
    MeasurableSet (failure part hh K e f k A i r p) := by
  rw [failure,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro b
  apply Past.measurableSet (j := FlexEnd.At.cut i b)
  intro x y eq
  simp only [Set.mem_ofPred_eq,outcome,eq.1,ReadTree.cut_prefix eq.2]

noncomputable def marginal (r : Fin L) (δ : ℝ≥0∞) : Criterion m q h where
  accepts p := μ (failure part hh K e f k A i r p) ≤ δ
  yes p yes := by
    have eq : failure part hh K e f k A i r p = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,_,no⟩ ↦ no (yes _)
    rw [eq,measure_empty]
    exact bot_le
  mono imp ok := by
    refine le_trans (measure_mono ?_) ok
    rintro _ ⟨b,hit,label,no⟩
    exact ⟨b,hit,label,fun yes ↦ no (imp _ yes)⟩

noncomputable def worst (a : Bits W) : ℝ≥0∞ :=
  ⨆ c, μ (itemFailure part hh K e f k A i a c)

theorem risk_eq (a : Bits W) :
    ENNReal.ofReal ((Y).risk a) = μ (⋃ c, itemFailure part hh K e f k A i a c) := by
  rw [← item_union]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem worst_le (a : Bits W) :
    worst part hh K e f k A i S a ≤ ENNReal.ofReal ((Y).risk a) := by
  rw [risk_eq]
  exact iSup_le fun c ↦ measure_mono (Set.subset_iUnion _ c)

theorem risk_le (a : Bits W) :
    ENNReal.ofReal ((Y).risk a) ≤ ↑(L * ((m+1)+(i.val+1))) * worst part hh K e f k A i S a := by
  rw [risk_eq]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin L × Criterion.Item m i, worst part hh K e f k A i S a :=
      Finset.sum_le_sum fun c _ ↦ le_iSup (fun j ↦ μ (itemFailure part hh K e f k A i a j)) c
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Criterion.items,
        nsmul_eq_mul]

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
