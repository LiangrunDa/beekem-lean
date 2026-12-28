module

public import Proofs.BeeKEM.Security.SelectLevelsPaths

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

noncomputable def strength (strict : Bool) : ℝ≥0∞ :=
  ⨆ δ : {δ : ℝ≥0∞ // Obstruction part hh K e f k A i S strict δ}, δ.val

local notation "v" => strength part hh K e f k A i S

theorem obstruction_iff (strict : Bool) (δ : ℝ≥0∞) :
    Obstruction part hh K e f k A i S strict δ ↔ δ < v strict := by
  rw [strength,lt_iSup_iff]
  constructor
  · rintro ⟨r,d,le,p⟩
    obtain ⟨ε,gt,tail⟩ := chain_raise part hh K e f k A i S p
    exact ⟨⟨ε,r,d,le,tail⟩,gt⟩
  rintro ⟨⟨_,r,d,le,p⟩,lt⟩
  exact ⟨r,d,le,chain_mono part hh K e f k A i S lt.le p⟩

theorem strict_le_critical : v true ≤ θ := by
  rw [← not_lt,← obstruction_iff]
  exact fun path ↦ (lt_irrefl _) (strict_lt part hh K e f k A i S _ path)

theorem critical_le_paths : θ ≤ ↑(Wide.count m q h + 1) * v false := by
  apply le_of_not_gt
  intro high
  have path := path_of_lt part hh K e f k A i S _ high
  exact (lt_irrefl _) ((obstruction_iff part hh K e f k A i S _ _).mp path)

theorem strength_le :
    v true ≤ v false := by
  rw [← not_lt,← obstruction_iff]
  rintro ⟨r,d,lt,p⟩
  have link (a b) (E : Evidence m q h) (yes : edge true E a b) : edge false E a b := by
    obtain ⟨early,s,need,mem,_⟩ := yes
    exact ⟨early,s,need,mem,by simp⟩
  have path : Obstruction part hh K e f k A i S false (v false) :=
    ⟨r,d,lt,p.map (fun _ ↦ id) (fun a b e ↦ e.mono (link a b))⟩
  exact (lt_irrefl _) ((obstruction_iff part hh K e f k A i S _ _).mp path)

theorem reaches_of_no_path (δ : ℝ≥0∞) (none : ¬ Obstruction part hh K e f k A i S false δ) :
    Reaches part hh K e f k A i S (↑(Wide.count m q h + 1) * δ) :=
  (reaches_iff _ _ _ _ _ _ _ _ _ _).mpr
    (le_of_not_gt fun high ↦ none (path_of_lt _ _ _ _ _ _ _ _ _ _ high))

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
