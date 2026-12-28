module

public import Proofs.BeeKEM.Security.SelectLevelsPeak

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

local notation "peakVal" => peak part hh K e f k A i S

theorem agree_rate {X Y : Set (Trial P n m q h)}
    (sub : ∀ x, Function.Injective (table x.1) → x ∈ X → x ∈ Y) :
    ν X ≤ ν Y + ε := by
  let bad := {x : Draw P m q h | ¬ Function.Injective (table x)}
  have le : X ⊆ Y ∪ bad ×ˢ Set.univ := by
    intro x hit
    by_cases inj : Function.Injective (table x.1)
    · exact .inl (sub x inj hit)
    exact .inr ⟨inj,Set.mem_univ _⟩
  have eq : ν (bad ×ˢ Set.univ) = ε := by
    rw [law,Measure.prod_prod,measure_univ,mul_one]
    rfl
  exact (measure_mono le).trans ((measure_union_le _ _).trans_eq (congrArg (_ + ·) eq))

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Phase.Private.Single
variable (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))
include locked limit

theorem compare_rates (r : Fin L) (p : Evidence m q h → Prop) :
    let x := ν (occurrences part hh K e f k A i r p)
    let y := publicCost part hh K e f k A i S r p
    x ≤ y + ε ∧ y ≤ x + ε := by
  obtain ⟨d,rfl,before⟩ := locked
  rw [publicCost_eq part hh K e f k A S d before limit]
  exact ⟨agree_rate S (fun _ inj ↦ (agree_of_injective part hh K e f k A _ r p inj).mpr),
    agree_rate S (fun _ inj ↦ (agree_of_injective part hh K e f k A _ r p inj).mp)⟩

theorem high_to_public (r : Fin L) (δ : ℝ≥0∞) (p : Evidence m q h → Prop) :
    High (C r (δ+ε)) p → High (J r δ) p := by
  rw [high_iff,high_public]
  intro high
  exact lt_of_not_ge fun low ↦ high.not_ge
    ((compare_rates part hh K e f k A i S locked limit r p).1.trans (add_le_add_left low _))

theorem high_of_public (r : Fin L) (δ : ℝ≥0∞) (p : Evidence m q h → Prop) :
    High (J r (δ+ε)) p → High (C r δ) p := by
  rw [high_iff,high_public]
  intro high
  exact lt_of_not_ge fun low ↦ high.not_ge
    ((compare_rates part hh K e f k A i S locked limit r p).2.trans (add_le_add_left low _))

theorem peak_le : peakVal ≤ θ + ε := by
  rw [← not_lt,← public_path_iff]
  rintro ⟨r,d,le,path⟩
  have transfer := high_of_public part hh K e f k A i S locked limit r (θ)
  have bad : Obstruction part hh K e f k A i S true (θ) :=
    ⟨r,d,le,path.map (fun _ ↦ transfer _) (fun _ _ ↦ transfer _)⟩
  exact (lt_irrefl _) (strict_lt part hh K e f k A i S _ bad)

theorem critical_le_peak : θ ≤ ↑(Wide.count m q h+1) * (peakVal + ε) := by
  apply le_of_not_gt
  intro high
  obtain ⟨r,d,le,path⟩ := path_of_lt part hh K e f k A i S _ high
  have transfer := high_to_public part hh K e f k A i S locked limit r (peakVal)
  have bad : PublicPath part hh K e f k A i S (peakVal) :=
    ⟨r,d,le,path.map (fun _ ↦ transfer _) (fun a b link ↦
      public_unique part hh K e f k A i S r _ a b (transfer _ link))⟩
  exact (lt_irrefl _) ((public_path_iff part hh K e f k A i S _).mp bad)

theorem compatible_iff_no_path (clean : ε = 0) :
    Compatible part hh K e f k A i S ↔ ¬ PublicPath part hh K e f k A i S 0 := by
  rw [← peak_zero]
  have a := peak_le part hh K e f k A i S locked limit
  have b := critical_le_peak part hh K e f k A i S locked limit
  obtain ⟨d,rfl,before⟩ := locked
  rw [← critical_zero part hh K e f k A d S before limit]
  rw [clean,add_zero] at a b
  constructor
  · exact fun zero ↦ le_antisymm (a.trans_eq zero) bot_le
  intro zero
  rw [zero,mul_zero] at b
  exact le_antisymm b bot_le

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
