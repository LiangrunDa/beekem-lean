module

public import Proofs.BeeKEM.Security.CommonPackLabelFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {α : Nat → Nat → Type} {m q B W : Nat → Nat} {F : Family α m q B W}

def Family.Matches (F : Family α m q B W) (z k : Nat) (t : Transcript (User (m z))) : Prop :=
  ∃ a, ((F.data z k).trace a).log = t.log ∧ ((F.data z k).trace a).dag = t.dag

theorem Family.Samples.qualifies_of_match (R : F.Samples) (ok : R.Checked)
    {z k : Nat} (hk : 1 ≤ k) {t : Transcript (User (m z))} (seen : F.Matches z k t) :
    R.schedule.Qualifies z k t := by
  obtain ⟨a,log,dag⟩ := seen
  obtain ⟨i,good⟩ := R.qualifies ok z k hk a
  refine ⟨i,?_⟩
  simpa only [ValidMask,Online.planWith,RowPlan.selected,log,dag] using good

variable {P : Nat → Suite} {bits h : Nat → Nat}
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def ideal (z k : Nat) (x : Draw (P z) (m z) (q z) (h z)) (y : Nat → Bits (bits z)) :
    Transcript (User (m z)) :=
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))

abbrev Scored (z k : Nat) := {t : Transcript (User (m z)) //
  ∃ x y, Valid (K z) x ∧ t = ideal hh K e f A z k x y ∧ Game.Accept k true t}

def Family.Contains (F : Family α m q B W) : Prop :=
  ∀ z k, 1 ≤ k → ∀ t : Scored hh K e f A z k, F.Matches z k t.val

theorem contains_scored (G : Family (Scored hh K e f A) m q B W)
    (record : ∀ z k t, (G.data z k).trace t = t.val) : G.Contains hh K e f A :=
  fun z k _ t ↦ ⟨t,congrArg Transcript.log (record z k t),congrArg Transcript.dag (record z k t)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

def Family.Exceptions (F : Family α m q B W) : Prop :=
  UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) {x | ∃ y,
    let t := ideal hh K e f A z k x y
    Game.Accept k true t ∧ ¬ F.Matches z k t}

theorem Family.Samples.rare (R : F.Samples) (ok : R.Checked)
    (small : F.Exceptions hh K e f A S) : R.schedule.Rare hh K e S f A := by
  refine UniformSmall.mono small fun _ _ hk ↦ measure_mono ?_
  rintro x ⟨y,accept,miss⟩
  exact ⟨y,accept,fun seen ↦ miss (R.qualifies_of_match ok hk seen)⟩

theorem Family.Samples.covered (R : F.Samples) (ok : R.Checked)
    (v : Dual.Consistent K S) (all : F.Contains hh K e f A) :
    R.schedule.Covered hh K e S f A := by
  intro z k hk
  refine (Wide.valid (S z) (m z) (q z) (h z) (v z)).mono ?_
  intro x valid y _ _ accept
  exact R.qualifies_of_match ok hk (all z k hk ⟨_,x,y,valid,rfl,accept⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
