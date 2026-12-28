module

public import Proofs.BeeKEM.Security.CommonAutoFamily
public import Proofs.BeeKEM.Security.CommonIntervalClipSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Compact

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {X I : Nat → Type} {bits m q w a h : Nat → Nat}

def width (q a : Nat → Nat) := fun z ↦ RowCode.length (q z) (a z)

theorem width_poly (pq : PolyBound q) (pa : PolyBound a) : PolyBound (width q a) := by
  have p := pq.add (PolyBound.const 2)
  unfold width
  simp only [RowCode.length, sq]
  exact pa.mul ((p.mul p).add (PolyBound.const 1))

abbrev Seeds (U : Scheme P X I bits m q w) (a : Nat → Nat) :=
  ∀ z k, Picks (U.menu z k) (a z)

theorem seeds (U : Scheme P X I bits m q w) (pos : ∀ z, 0 < a z) :
    Nonempty (Seeds U a) :=
  ⟨fun z k ↦ Classical.choice (picks (U.menu z k) (pos z))⟩

def shared {U : Scheme P X I bits m q w}
    {V : ∀ z, RowCode.Vectors (q z) (w z)}
    {key : ∀ z : Nat, Nat → X z → Grouping.Labels (q z)}
    (R : ∀ z, RowCode.Pick (V z) (a z))
    (ok : ∀ z k x, RowCode.Renamed (V z) (U.menu z k x) (key z k x)) : Seeds U a :=
  fun z k ↦ Picks.shared (R z) (ok z k)

def reduce (U : Scheme P X I bits m q w) (R : Seeds U a) :
    Scheme P X I bits m q (width q a) where
  menu z k := (R z k).menus
  initial := U.initial
  look := U.look

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (U : Tagged P X bits m q w) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Rare (a : Nat → Nat) : Prop :=
  UniformSmall fun z k ↦
    law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))
      (Census.test (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) k
        (fun x t ↦ ¬ meets (abundant (U.menu z k) (a z) k (all (m z))) k
          (U.initial z k) (U.look z k)
          (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) x t) false)

variable {U hh K e S f A}

theorem rare_iff : Rare U hh K e S f A w ↔ Low U hh K e S f A := by
  simp only [Low, missing, offers_iff_abundant, Rare]

theorem increase {b : Nat → Nat} (good : Rare U hh K e S f A a)
    (le : ∀ z, a z ≤ b z) : Rare U hh K e S f A b := by
  refine good.mono fun z k _ ↦ measure_mono ?_
  intro ω bad pass
  apply bad
  apply not_not.mpr
  exact (not_not.mp pass).trans (Nat.mul_le_mul_right _ (le z))

theorem low (R : Seeds U a) (good : Rare U hh K e S f A a) :
    Low (reduce U R) hh K e S f A := by
  refine good.mono fun z k _ ↦ measure_mono ?_
  intro ω bad pass
  exact bad ((R z k).unconditional _ _ _ _ (Timing.actual_derived _ k ω
    (fun _ ↦ false) (A z (Derived.tags ω.1)) (f z)) pass)

theorem necessary (R : Seeds U a) (good : Low (reduce U R) hh K e S f A) :
    Low U hh K e S f A := by
  refine good.mono fun z k _ ↦ measure_mono ?_
  intro ω bad pass
  exact bad ((R z k).from_original pass)

theorem class_iff (pq : PolyBound q)
    (actors : Set (Derived.Actors P bits m q)) :
    (∃ w a : Nat → Nat, ∃ U : Tagged P X bits m q w, PolyBound a ∧ (∀ z, 0 < a z) ∧
      ∀ A ∈ actors, Rare U hh K e S f A a) ↔
    (∃ L : Nat → Nat, ∃ U : Tagged P X bits m q L, PolyBound L ∧
      ∀ A ∈ actors, Low U hh K e S f A) := by
  constructor
  · rintro ⟨_, _, V, pa, pos, rich⟩
    obtain ⟨R⟩ := seeds V pos
    exact ⟨_, reduce V R, width_poly pq pa, fun B mem ↦ low R (rich B mem)⟩
  · rintro ⟨L, V, pl, ok⟩
    exact ⟨L, fun z ↦ L z + 1, V, pl.add (PolyBound.const 1), fun _ ↦ Nat.succ_pos _,
      fun B mem ↦ increase (rare_iff.mpr (ok B mem)) fun z ↦ Nat.le_succ _⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Compact
