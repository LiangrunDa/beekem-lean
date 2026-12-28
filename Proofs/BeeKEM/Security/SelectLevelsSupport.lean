module

public import Proofs.BeeKEM.Security.SelectLevelsNull

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (d : Target.Choice m q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (S : Sources P Unit)

    (before : ∀ tags, Target.Before d (A tags))
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1))

include before limit

theorem marginal_zero (r : Fin L) (p : Evidence m q h → Prop) :
    (marginal part hh K e f k A d.2.2.1 S r 0).accepts p ↔ ∀ E ∈ reached part hh K e f k A d.2.2.1 S r, p E := by
  let test := fun (x : Draw P m q h) (t : Transcript (User m)) ↦
    Screen.Accept k d.2.2.1.val t ∧ part d.2.2.1 t = r ∧
      ¬ p (Evidence.observe k t (HeaderLog.equalities (table x)))
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  have eq : failure part hh K e f k A d.2.2.1 r p =
      Endpoint.switched D f B k d test true ∪ Endpoint.switched D f B k d test false := by
    ext x
    change (∃ b, test x.1 (outcome hh K e f k A d.2.2.1 b x)) ↔
      test x.1 (outcome hh K e f k A d.2.2.1 true x) ∨ test x.1 (outcome hh K e f k A d.2.2.1 false x)
    rw [Bool.exists_bool,or_comm]
  change law (draws S m q h) (uniform n) (failure part hh K e f k A d.2.2.1 r p) ≤ 0 ↔ _
  rw [nonpos_iff_eq_zero,eq,Endpoint.union_null_iff D f B k d test (draws S m q h)
    (fun _ ↦ before _) (fun _ ↦ limit _),ae_iff_of_countable]
  constructor
  · rintro none _ ⟨x,y,mass,hit,label,rfl⟩
    exact Classical.byContradiction fun no ↦ none x mass y ⟨hit,label,no⟩
  rintro all x mass y ⟨hit,label,no⟩
  exact no (all _ ⟨x,y,mass,hit,label,rfl⟩)

theorem fits_zero (r : Fin L) (M : Profile m q) :
    (marginal part hh K e f k A d.2.2.1 S r 0).Fits M ↔ ∀ E ∈ reached part hh K e f k A d.2.2.1 S r, E.Valid M := by
  simp only [Criterion.Fits, marginal_zero part hh K e f k A d S before limit]
  constructor
  · rintro ⟨init,row⟩ E mem
    exact ⟨fun x hit ↦ init x hit E mem,fun j ↦ row j E mem⟩
  exact fun all ↦ ⟨fun x hit E mem ↦ (all E mem).1 x hit,fun j E mem ↦ (all E mem).2 j⟩

theorem zero_iff_compatible :
    Reaches part hh K e f k A d.2.2.1 S 0 ↔ Compatible part hh K e f k A d.2.2.1 S := by
  unfold Reaches Compatible
  refine forall_congr' fun r ↦ ?_
  rw [Criterion.reaches_iff,← Evidence.common_inputs hh (row_allowed part hh K e f k A d.2.2.1 S r),
    Evidence.common_iff hh]
  simp only [fits_zero part hh K e f k A d S before limit]

theorem critical_zero :
    critical part hh K e f k A d.2.2.1 S = 0 ↔ Compatible part hh K e f k A d.2.2.1 S := by
  rw [← zero_iff_compatible part hh K e f k A d S before limit,reaches_iff,nonpos_iff_eq_zero]

theorem risk_zero (a : Bits (Advice.width m h L d.2.2.1)) :
    (survey part hh K e f k A d.2.2.1 S).risk a = 0 ↔ (install part h d.2.2.1 a).Covers hh K e f k A d.2.2.1 S := by
  have eq : (survey part hh K e f k A d.2.2.1 S).risk a = 0 ↔ worst part hh K e f k A d.2.2.1 S a ≤ 0 := by
    constructor
    · intro zero
      simpa only [zero,ENNReal.ofReal_zero] using worst_le part hh K e f k A d.2.2.1 S a
    intro low
    have le := risk_le part hh K e f k A d.2.2.1 S a
    rw [le_antisymm low bot_le,mul_zero,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at le
    exact le_antisymm le ((survey part hh K e f k A d.2.2.1 S).risk_nonneg _)
  rw [eq,worst_iff]
  change _ ↔ (Groups.mk part (install part h d.2.2.1 a).profile).Covers hh K e f k A d.2.2.1 S
  rw [covers_iff]
  simp only [fits_zero part hh K e f k A d S before limit,install_deep part h d.2.2.1 a,true_and]

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
