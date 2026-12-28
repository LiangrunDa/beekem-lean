module

public import Proofs.BeeKEM.Security.CommonIntervalSubmenu
public import Proofs.BeeKEM.Security.CommonSampleFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Compile (Catalog Schedule)
open Residual (magnitude)

section Finite

variable {m q w : Nat} {P : Suite}

theorem chosen_false_iff (C : Menu m q w) (k : Nat) (use : Access m)
    (t : Transcript (User m)) :
    C.chosen k use t = false ↔ Sample.scarce C k use t w := by
  rw [← Bool.not_eq_true, chosen_iff, not_not]

end Finite

variable {m q w a : Nat → Nat} {C : Catalog m q w}

def width (m q a : Nat → Nat) := fun z ↦ length (m z) (q z) (a z)

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (pa : PolyBound a) :
    PolyBound (width m q a) :=
  let pr := pq.add (PolyBound.const 1)
  let pn := (pm.add (PolyBound.const 1)).add pr
  pa.mul ((pr.add (pn.add (pr.mul pn))).add (PolyBound.const 1))

abbrev Picks (C : Catalog m q w) (a : Nat → Nat) := ∀ z k, Pick (C z k) (a z)

theorem exists_picks (C : Catalog m q w) (pos : ∀ z, 0 < a z) : Nonempty (Picks C a) :=
  ⟨fun z k ↦ Classical.choice (exists_pick (C z k) (pos z))⟩

def compact (T : Picks C a) : Catalog m q (width m q a) :=
  fun z k ↦ (T z k).menu

variable {P : Nat → Suite} {bits h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {use : Schedule m} {p : Residual.Rules m}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

noncomputable def risk (C : Catalog m q w) (use : Schedule m) (p : Residual.Rules m)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (S : ∀ z, Sources (P z) Unit) (A : Derived.Actors P bits m q) : Residual.Amount :=
  fun z k ↦ Mass.risk ((C z k).design k (use z k)) (p z k) (hh z) (K z) (e z) (f z) (S z) (A z)

theorem risk_eq (z k : Nat) :
    risk C use p hh K e f S A z k = Sample.densityLoss C use p hh K e f S A w z k +
      Sample.increase p hh K e f S A z k := by
  simp only [risk, Mass.risk, Mass.penalty, Menu.design, Mass.miss, chosen_false_iff,
    Sample.densityLoss, Sample.low, Sample.increase, Sample.drift]

theorem risk_iff :
    UniformSmall (magnitude (risk C use p hh K e f S A)) ↔
      Sample.Rare C use p hh K e f S A w := by
  have low (z k) : 0 ≤ Sample.densityLoss C use p hh K e f S A w z k := measureReal_nonneg
  have high (z k) : 0 ≤ Sample.increase p hh K e f S A z k := le_max_left _ _
  constructor
  · intro small
    constructor
    · refine small.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (low z k), risk_eq]
      exact (le_add_of_nonneg_right (high z k)).trans (le_abs_self _)
    · refine small.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (high z k), risk_eq]
      exact (le_add_of_nonneg_left (low z k)).trans (le_abs_self _)
  · rintro ⟨small, mild⟩
    refine (small.add mild).mono fun z k _ ↦ ?_
    rw [magnitude, risk_eq]
    exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans ENNReal.ofReal_add_le

theorem rare (T : Picks C a) (good : Sample.Rare C use p hh K e f S A a) :
    Sample.Rare (compact T) use p hh K e f S A (width m q a) := by
  refine ⟨good.1.mono fun z k _ ↦ ENNReal.ofReal_le_ofReal ?_, good.2⟩
  simp only [Sample.densityLoss, Sample.low, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun _ hit ↦ ⟨hit.1, (T z k).transfer hit.2⟩

theorem small (T : Picks C a) (good : Sample.Rare C use p hh K e f S A a) :
    UniformSmall (magnitude (risk (compact T) use p hh K e f S A)) :=
  risk_iff.mpr (rare T good)

theorem class_iff (pm : PolyBound m) (pq : PolyBound q)
    (classOf : Derived.Actors P bits m q → Prop) :
    (∃ w a, (∀ z, 0 < a z) ∧ PolyBound a ∧ ∃ C : Catalog m q w, ∀ A, classOf A →
      Sample.Rare C use p hh K e f S A a) ↔
    (∃ L, PolyBound L ∧ ∃ C : Catalog m q L, ∀ A, classOf A →
      UniformSmall (magnitude (risk C use p hh K e f S A))) := by
  constructor
  · rintro ⟨w, a, pos, pa, C, good⟩
    obtain ⟨T⟩ := exists_picks C pos
    exact ⟨_, width_poly pm pq pa, compact T, fun A ok ↦ small T (good A ok)⟩
  · rintro ⟨L, pl, C, good⟩
    exact ⟨L, L, fun z ↦ (Nat.zero_le _).trans_lt (C z 0).fallback.isLt, pl, C,
      fun A ok ↦ risk_iff.mp (good A ok)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Submenu
