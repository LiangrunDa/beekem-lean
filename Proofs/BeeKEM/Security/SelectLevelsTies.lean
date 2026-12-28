module

public import Proofs.BeeKEM.Security.SelectLevelsStrength

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Links

variable {E : Evidence m q h} {M : Profile m q} {C : Criterion m q h}
    {a b : Address m q h} {i : Slot q} {s : Finset (Address m q h)}

theorem same_key {tab : Table P m q h} {t : Transcript (User m)} {k : Nat}
    {c : Address m q h}
    (need : demand (Evidence.observe k t (HeaderLog.equalities tab)) a s)
    (left : b ∈ s) (right : c ∈ s) : tab b = tab c := by
  rcases a with x|yl|⟨j,l⟩
  · contradiction
  · contradiction
  obtain ⟨d,_,ps,get,mem⟩ := need
  simp only [Evidence.observe,Evidence.view] at get
  split at get
  · rw [List.getElem?_map] at get
    obtain ⟨xs,_,rfl⟩ := Option.map_eq_some_iff.mp get
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
    exact ((HeaderLog.equalities_faithful tab).label_iff _ _).mp
      ((Evidence.mem_group.mp left).trans (Evidence.mem_group.mp right).symm)
  simp at get

theorem strict_of_injective {tab : Table P m q h} {t : Transcript (User m)} {k : Nat}
    (inj : Function.Injective tab)
    (link : edge false (Evidence.observe k t (HeaderLog.equalities tab)) a b) :
    edge true (Evidence.observe k t (HeaderLog.equalities tab)) a b := by
  obtain ⟨early,s,need,inside,_⟩ := link
  exact ⟨early,s,need,inside,fun _ _ mem _ ↦ inj (same_key need mem inside)⟩

end Links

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

noncomputable def repeats (S : Sources P Unit) (m q h : Nat) : ℝ≥0∞ :=
  draws S m q h {x | ¬ Function.Injective (table x)}

local notation "ε" => repeats S m q h
local notation "valAt" => strength part hh K e f k A i S

theorem edge_le (r : Fin L) (a b : Address m q h) :
    ν (occurrences part hh K e f k A i r (fun E ↦ edge false E a b)) ≤
    ν (occurrences part hh K e f k A i r (fun E ↦ edge true E a b)) + ε := by
  let bad := {x : Draw P m q h | ¬ Function.Injective (table x)}
  let events := fun v ↦ occurrences part hh K e f k A i r (fun E ↦ edge v E a b)
  have sub : events false ⊆ events true ∪ bad ×ˢ Set.univ := by
    rintro x ⟨u,hit,same,link⟩
    by_cases inj : Function.Injective (table x.1)
    · exact .inl ⟨u,hit,same,strict_of_injective inj link⟩
    exact .inr ⟨inj,Set.mem_univ _⟩
  have eq : ν (bad ×ˢ Set.univ) = ε := by
    rw [law,Measure.prod_prod,measure_univ,mul_one]
    rfl
  exact (measure_mono sub).trans ((measure_union_le _ _).trans_eq (congrArg (_ + ·) eq))

theorem force_chain (δ : ℝ≥0∞)
    (p : Obstruction part hh K e f k A i S false (δ + ε)) :
    Obstruction part hh K e f k A i S true δ := by
  obtain ⟨r,d,le,chain⟩ := p
  refine ⟨r,d,le,chain.map ?_ ?_⟩
  · intro a high
    rw [high_iff] at high ⊢
    exact lt_of_le_of_lt le_self_add high
  intro a b high
  rw [high_iff] at high ⊢
  exact lt_of_not_ge fun low ↦ high.not_ge
    ((edge_le part hh K e f k A i S r a b).trans (add_le_add_left low _))

theorem possible_le_strict :
    valAt false ≤ valAt true + ε := by
  rw [← not_lt,← obstruction_iff]
  intro path
  exact (lt_irrefl _) ((obstruction_iff part hh K e f k A i S true _).mp
    (force_chain part hh K e f k A i S _ path))

theorem critical_le_strict :
    θ ≤ ↑(Wide.count m q h+1) * (valAt true + ε) :=
  (critical_le_paths part hh K e f k A i S).trans
    (mul_le_mul_right (possible_le_strict part hh K e f k A i S) _)

theorem paths_zero (none : ε = 0) :
    θ = 0 ↔ valAt true = 0 := by
  constructor
  · intro zero
    exact le_antisymm ((strict_le_critical part hh K e f k A i S).trans_eq zero) bot_le
  intro zero
  have le := critical_le_strict part hh K e f k A i S
  rw [zero,none,add_zero,mul_zero] at le
  exact le_antisymm le bot_le

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
