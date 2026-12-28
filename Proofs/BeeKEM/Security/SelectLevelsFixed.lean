module

public import Proofs.BeeKEM.Security.SelectLevelsConflict

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def fixed (h : Nat) (a : Bits (Advice.width m h L i)) : Proposal m q h L i where
  offer r _ := (install part h i a).profile r
  deep r _ := install_deep part h i a r

theorem fixed_valid (a : Bits (Advice.width m h L i)) (r : Fin L) {E : Evidence m q h}
    {M : Profile m q} {x : Trial P n m q h} (ok : x ∈ clear part hh K e f k A i a)
    (hit : report part hh K e f k A i (fixed part i h a) r x E M) :
    M = (install part h i a).profile r ∧ E.Valid M := by
  obtain ⟨⟨b,yes,label,rfl⟩,rfl⟩ := hit
  refine ⟨rfl,?_⟩
  subst r
  exact (mem_clear part hh K e f k A i a x).mp ok b yes

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

local notation "W" => Advice.width m h L i
local notation "μ" => law (draws S m q h) (uniform n)
local notation "Y" => survey part hh K e f k A i S

local notation "θ" => critical part hh K e f k A i S
local notation "π₂" => conflictRate part hh K e f k A i

theorem fixed_bound (a : Bits W) :
    π₂ (fixed part i h a) S ≤ 2 * ENNReal.ofReal ((Y).risk a) := by
  let X := (clear part hh K e f k A i a)ᶜ
  have sub : conflict part hh K e f k A i (fixed part i h a) ⊆
      (X ×ˢ Set.univ) ∪ (Set.univ ×ˢ X) := by
    intro p bad
    by_cases l : p.1 ∈ X
    · exact .inl ⟨l,Set.mem_univ _⟩
    by_cases r : p.2 ∈ X
    · exact .inr ⟨Set.mem_univ _,r⟩
    obtain ⟨u,E,M,F,N,first,second,no⟩ := Set.mem_iUnion.mp bad
    obtain ⟨rfl,yes⟩ := fixed_valid part hh K e f k A i a u (not_not.mp l) first
    obtain ⟨rfl,ok⟩ := fixed_valid part hh K e f k A i a u (not_not.mp r) second
    rw [Profile.merge_self] at no
    exact (no ⟨yes,ok⟩).elim
  have exactRisk : ENNReal.ofReal ((Y).risk a) = μ X := by
    rw [risk_eq,← item_union]
  refine (measure_mono sub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,one_mul,exactRisk,two_mul]

theorem conflict_iff_zero :
    θ = 0 ↔ ∃ D, π₂ D S = 0 := by
  constructor
  · intro zero
    refine ⟨fixed part i h (Y).best,?_⟩
    have good := best_le_critical part hh K e f k A i S
    rw [zero,mul_zero,nonpos_iff_eq_zero] at good
    have low := fixed_bound part hh K e f k A i S (Y).best
    rwa [good,mul_zero,nonpos_iff_eq_zero] at low
  rintro ⟨D,no⟩
  have done := critical_sq part hh K e f k A i D S
  simpa only [no,nonpos_iff_eq_zero,sq_eq_zero_iff] using done

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
