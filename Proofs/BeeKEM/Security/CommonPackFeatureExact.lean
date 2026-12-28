module

public import Proofs.BeeKEM.Security.CommonPackFeatureClass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

open MeasureTheory IdealSecret SingleChallenge Batch.Path

abbrev Exclusions (P : Nat → Suite) (m q h : Nat → Nat) :=
  ∀ z, Nat → Set (Draw (P z) (m z) (q z) (h z))

variable {P : Nat → Suite} {bits m q h B W : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (D : Schema m q B W)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

abbrev Reachable (skip : Exclusions P m q h) (z k : Nat) :=
  {t : Transcript (User (m z)) // ∃ x y,
    draws (S z) (m z) (q z) (h z) {x} ≠ 0 ∧ x ∉ skip z k ∧
    t = Labeling.ideal hh K e f A z k x y ∧ Game.Accept k true t}

def Schema.Possible (skip : Exclusions P m q h) : Prop :=
  D.Classifies (α := Reachable hh K e S f A skip) (fun _ _ t ↦ t.val)

theorem Schema.possible_iff (skip : Exclusions P m q h) :
    D.Possible hh K e S f A skip ↔
      ∃ T, ∀ z k, 1 ≤ k → ∀ x, draws (S z) (m z) (q z) (h z) {x} ≠ 0 →
        x ∉ skip z k → ∀ y, Game.Accept k true (Labeling.ideal hh K e f A z k x y) →
          (D.schedule T).Qualifies z k (Labeling.ideal hh K e f A z k x y) := by
  rw [Possible, D.classifies_iff]
  refine exists_congr fun _ ↦ ⟨fun ok z k hk x mass keep y win ↦
    ok z k hk ⟨_,x,y,mass,keep,rfl,win⟩,?_⟩
  rintro ok z k hk ⟨_,x,y,mass,keep,rfl,win⟩
  exact ok z k hk x mass keep y win

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]

theorem Schema.covered_iff :
    (∃ T, (D.schedule T).Covered hh K e S f A) ↔
      D.Possible hh K e S f A (fun _ _ ↦ ∅) := by
  rw [D.possible_iff]
  refine exists_congr fun T ↦ ⟨?_,?_⟩
  · exact fun all z k hk x pos _ ↦ ae_iff_of_countable.mp (all z k hk) x pos
  exact fun all z k hk ↦ ae_iff_of_countable.mpr
    (fun x pos ↦ all z k hk x pos (Set.notMem_empty _))

theorem Schema.rare_iff :
    (∃ T, (D.schedule T).Rare hh K e S f A) ↔
      ∃ skip : Exclusions P m q h,
        UniformSmall (fun z k ↦ draws (S z) (m z) (q z) (h z) (skip z k)) ∧
          D.Possible hh K e S f A skip := by
  constructor
  · rintro ⟨T,small⟩
    let E : Exclusions P m q h := fun z k ↦ {x | ∃ y,
      let t := Labeling.ideal hh K e f A z k x y
      Game.Accept k true t ∧ ¬ (D.schedule T).Qualifies z k t}
    refine ⟨E,small,(D.possible_iff hh K e S f A E).mpr ⟨T,?_⟩⟩
    intro z k _ x _ kept y hit
    exact Classical.byContradiction fun miss ↦ kept ⟨y,hit,miss⟩
  rintro ⟨E,small,ok⟩
  obtain ⟨T,all⟩ := (D.possible_iff hh K e S f A E).mp ok
  refine ⟨T,UniformSmall.mono small fun z k hk ↦ measure_mono_ae ?_⟩
  apply ae_iff_of_countable.mpr
  rintro x mass ⟨y,hit,miss⟩
  exact Classical.byContradiction fun keep ↦ miss (all z k hk x mass keep y hit)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
