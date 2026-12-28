module

public import Proofs.BeeKEM.Security.SelectLevelsChains

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

open Links

local notation "ν" => law (draws S m q h) (uniform n)
local notation "θ" => critical part hh K e f k A i S

local notation "C" => marginal part hh K e f k A i S

def occurrences (r : Fin L) (p : Evidence m q h → Prop) : Set (Trial P n m q h) :=
  {x | ∃ b, let t := outcome hh K e f k A i b x
            Screen.Accept k i.val t ∧ part i t = r ∧
            p (Evidence.observe k t (HeaderLog.equalities (table x.1)))}

theorem high_iff (r : Fin L) (δ : ℝ≥0∞) (p : Evidence m q h → Prop) :
    High (C r δ) p ↔ δ < ν (occurrences part hh K e f k A i r p) := by
  change ¬ ν (failure part hh K e f k A i r (fun E ↦ ¬ p E)) ≤ δ ↔ _
  simp only [failure,occurrences,not_not,not_le]

theorem combines (r : Fin L) (δ : ℝ≥0∞) :
    Combines (C r (↑(Wide.count m q h+1)*δ)) (C r δ) := by
  intro p ok
  let F := failure part hh K e f k A i r
  have sub : F (fun E ↦ ∀ j, p j E) ⊆ ⋃ j, F (p j) := by
    rintro x ⟨b,hit,label,no⟩
    obtain ⟨j,bad⟩ := not_forall.mp no
    exact Set.mem_iUnion.mpr ⟨j,b,hit,label,bad⟩
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  calc
    _ ≤ ∑ _ : Option (Address m q h), δ := Finset.sum_le_sum fun j _ ↦ ok j
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,
        Fintype.card_congr (code m q h), Fintype.card_fin,nsmul_eq_mul]

def Obstruction (strict : Bool) (δ : ℝ≥0∞) : Prop :=
  ∃ r, ∃ d ≤ i.val+1, Chain (C r δ) strict (Links.root hh i) d

theorem strict_lt (δ : ℝ≥0∞) (path : Obstruction part hh K e f k A i S true δ) :
    δ < θ := by
  rw [← not_le,← reaches_iff]
  obtain ⟨r,d,_,p⟩ := path
  exact fun yes ↦ p.rejects ((root_mark hh).mpr (yes r))

theorem path_of_lt (δ : ℝ≥0∞) (high : ↑(Wide.count m q h+1)*δ < θ) :
    Obstruction part hh K e f k A i S false δ := by
  rw [← not_le,← reaches_iff,Reaches,not_forall] at high
  obtain ⟨r,no⟩ := high
  obtain ⟨d,p⟩ := chain_of_unmarked (combines part hh K e f k A i S r δ)
    (fun yes ↦ no ((root_mark hh).mp yes))
  exact ⟨r,d,p.bound,p⟩

theorem chain_mono {r : Fin L} {a : Address m q h} {d : Nat} {strict : Bool}
    {δ ε : ℝ≥0∞} (le : δ ≤ ε) (p : Chain (C r ε) strict a d) :
    Chain (C r δ) strict a d := by
  have down (f' : Evidence m q h → Prop) : High (C r ε) f' → High (C r δ) f' := by
    rw [high_iff,high_iff]
    exact le.trans_lt
  exact p.map (fun _ ↦ down _) (fun _ _ ↦ down _)

theorem chain_raise {r : Fin L} {a : Address m q h} {d : Nat} {strict : Bool}
    {δ : ℝ≥0∞} (p : Chain (C r δ) strict a d) :
    ∃ ε, δ < ε ∧ Chain (C r ε) strict a d := by
  induction p with
  | halt bad =>
    rw [high_iff] at bad
    obtain ⟨ε,lt,small⟩ := exists_between bad
    exact ⟨ε,lt,.halt ((high_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr small)⟩
  | step link _ ih =>
    rw [high_iff] at link
    obtain ⟨ε,lt,small⟩ := exists_between link
    obtain ⟨γ,gt,tail⟩ := ih
    exact ⟨min ε γ,lt_min lt gt,.step ((high_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ((min_le_left ε γ).trans_lt small))
      (chain_mono part hh K e f k A i S (min_le_right _ _) tail)⟩

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
