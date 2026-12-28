module

public import Proofs.BeeKEM.Security.SelectLevelsPublic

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

local notation "J" => publicCheck part hh K e f k A i S
local notation "ε" => repeats S m q h

theorem public_unique (r : Fin L) (δ : ℝ≥0∞) (a b : Address m q h)
    (hit : High (J r δ) (fun E ↦ edge false E a b)) :
    High (J r δ) (fun E ↦ edge true E a b) := by
  rw [high_public] at hit ⊢
  refine hit.trans_le (measure_mono ?_)
  rintro x ⟨u,yes,tag,e⟩
  exact ⟨u,yes,tag,Evidence.byLog_unique e⟩

def PublicPath (δ : ℝ≥0∞) : Prop :=
  ∃ r, ∃ d ≤ i.val+1, Chain (J r δ) true (Links.root hh i) d

noncomputable def peak : ℝ≥0∞ :=
  ⨆ δ : {δ : ℝ≥0∞ // PublicPath part hh K e f k A i S δ}, δ.val

theorem public_chain_mono {r : Fin L} {a : Address m q h} {d : Nat}
    {δ γ : ℝ≥0∞} (le : δ ≤ γ) (p : Chain (J r γ) true a d) :
    Chain (J r δ) true a d := by
  have down (f' : Evidence m q h → Prop) : High (J r γ) f' → High (J r δ) f' := by
    rw [high_public,high_public]
    exact le.trans_lt
  exact p.map (fun _ ↦ down _) (fun _ _ ↦ down _)

theorem public_chain_raise {r : Fin L} {a : Address m q h} {d : Nat}
    {δ : ℝ≥0∞} (p : Chain (J r δ) true a d) :
    ∃ γ, δ < γ ∧ Chain (J r γ) true a d := by
  induction p with
  | halt bad =>
    rw [high_public] at bad
    obtain ⟨γ,lt,small⟩ := exists_between bad
    exact ⟨γ,lt,.halt ((high_public _ _ _ _ _ _ _ _ _ _ _ _).mpr small)⟩
  | step link _ ih =>
    rw [high_public] at link
    obtain ⟨u,lt,small⟩ := exists_between link
    obtain ⟨γ,gt,tail⟩ := ih
    exact ⟨min u γ,lt_min lt gt,.step ((high_public _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ((min_le_left u γ).trans_lt small))
      (public_chain_mono part hh K e f k A i S (min_le_right _ _) tail)⟩

theorem public_path_iff (δ : ℝ≥0∞) :
    PublicPath part hh K e f k A i S δ ↔ δ < peak part hh K e f k A i S := by
  rw [peak,lt_iSup_iff]
  constructor
  · rintro ⟨r,d,le,p⟩
    obtain ⟨γ,gt,tail⟩ := public_chain_raise part hh K e f k A i S p
    exact ⟨⟨γ,r,d,le,tail⟩,gt⟩
  rintro ⟨⟨_,r,d,le,p⟩,lt⟩
  exact ⟨r,d,le,public_chain_mono part hh K e f k A i S lt.le p⟩

theorem peak_zero :
    peak part hh K e f k A i S = 0 ↔ ¬ PublicPath part hh K e f k A i S 0 := by
  rw [public_path_iff,not_lt,nonpos_iff_eq_zero]

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
