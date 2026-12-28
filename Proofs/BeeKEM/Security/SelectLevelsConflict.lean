module

public import Proofs.BeeKEM.Security.SelectLevelsOffers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

structure Proposal (m q h L : Nat) (i : Slot q) where
  offer : Fin L → Evidence m q h → Profile m q
  deep : ∀ r E, h ≤ (offer r E).keep i

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable (D : Proposal m q h L i)

def report (r : Fin L) : Offers (Trial P n m q h) m q h :=
  fun x E M ↦ x ∈ occurrences part hh K e f k A i r (fun F ↦ E = F) ∧ M = D.offer r E

local notation "records" => report part hh K e f k A i D

def conflict : Set (Trial P n m q h × Trial P n m q h) :=
  ⋃ r, (records r).clash

theorem sees_iff (r : Fin L) (p : Evidence m q h → Profile m q → Prop) :
    (records r).sees p = occurrences part hh K e f k A i r (fun E ↦ p E (D.offer r E)) := by
  ext x
  constructor
  · rintro ⟨E,M,⟨⟨b,hit,label,rfl⟩,rfl⟩,ok⟩
    exact ⟨b,hit,label,ok⟩
  rintro ⟨b,hit,label,ok⟩
  exact ⟨_,_,⟨⟨b,hit,label,rfl⟩,rfl⟩,ok⟩

theorem report_deep (r : Fin L) : (records r).Deep i := by
  rintro _ E _ ⟨_,rfl⟩
  exact D.deep r E

theorem denied_eq (r : Fin L) (B : Criterion.Boundary m h i) (c : B.Next) :
    (records r).denied B c = failure part hh K e f k A i r (Criterion.extendAt i B.val c.val) := by
  rw [Offers.denied,sees_iff]
  rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "ν" => law (draws S m q h) (uniform n)
local notation "θ" => critical part hh K e f k A i S

noncomputable def conflictRate : ℝ≥0∞ :=
  ((ν).prod ν) (conflict part hh K e f k A i D)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem report_observable (r : Fin L) : (records r).Observable := by
  intro p
  rw [sees_iff]
  simpa only [failure,occurrences,not_not] using
    failure_measurable part hh K e f k A i r (fun E ↦ ¬ p E (D.offer r E))

theorem measurable_conflict : MeasurableSet (conflict part hh K e f k A i D) :=
  MeasurableSet.iUnion fun r ↦ Offers.measurable_clash _ (report_observable part hh K e f k A i D r)

theorem critical_sq : (θ)^2 ≤ conflictRate part hh K e f k A i D S := by
  rcases eq_or_ne (θ) 0 with zero|pos
  · rw [zero,zero_pow (by decide : 2 ≠ 0)]
    exact bot_le
  obtain ⟨r,B,all⟩ := lower_certificate part hh K e f k A i S (pos.bot_lt)
  refine ((records r).square B (report_deep part hh K e f k A i D r)
    (report_observable part hh K e f k A i D r) (ν) ?_).trans
      (measure_mono (Set.subset_iUnion (fun u ↦ (records u).clash) r))
  intro c
  rw [denied_eq]
  exact all c

theorem reaches_of_conflict (δ : ℝ≥0∞)
    (low : conflictRate part hh K e f k A i D S ≤ δ^2) :
    Reaches part hh K e f k A i S δ := by
  rw [reaches_iff]
  exact le_of_not_gt fun gt ↦
    (ENNReal.pow_lt_pow_left (by decide : 2 ≠ 0) gt).not_ge
      ((critical_sq part hh K e f k A i D S).trans low)

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
