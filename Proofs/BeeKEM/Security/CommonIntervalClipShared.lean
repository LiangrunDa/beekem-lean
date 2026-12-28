module

public import Proofs.BeeKEM.Security.CommonIntervalClipFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open CoveringArray (Agrees)
open MeasureTheory IdealSecret SingleChallenge Batch.Path

structure Rows (q L : Nat) where
  entry : Fin L → Slot q → Bool
  pos : 0 < L

variable {q L m a k d cut : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {key : Grouping.Labels q}

def Rows.menu (R : Rows q L) (m : Nat) (key : Grouping.Labels q) : Menu m q L :=
  ⟨fun r ↦ ⟨fun _ ↦ true, R.entry r ∘ key⟩,⟨0,R.pos⟩⟩

theorem Rows.at (R : Rows q L) (key : Grouping.Labels q) (mark : User m → Bool)
    (cut : Nat) (r : Fin L) :
    restrict mark cut ((R.menu m key).mask r) =
      (suffix key mark cut).mask (R.entry r) :=
  suffix_eq key mark cut _

def sampled (T : RowCode.Pick (RowCode.complete q) a) : Rows q (RowCode.length q a) :=
  ⟨fun r ↦ RowCode.complete q (finFunctionFinEquiv.symm T.seed r), RowCode.long q T.pos⟩

theorem sampled_menu (T : RowCode.Pick (RowCode.complete q) a) (m : Nat) (key : Grouping.Labels q) :
    (sampled T).menu m key = T.menu (Grouping.allUsers m key).menu := rfl

def Enough (a : Nat) (R : Rows q L) : Prop :=
  ∀ {m : Nat} (key : Grouping.Labels q) (mark : User m → Bool) (cut k : Nat)
    (use : Access m) (t : Transcript (User m)),
    ¬ Sample.scarce (clipped mark cut (Grouping.allUsers m key).menu) k use t a →
      Hit (R.menu m key) mark cut k use t

theorem sampled_enough (T : RowCode.Pick (RowCode.complete q) a) : Enough a (sampled T) :=
  fun key _ _ _ _ _ rich ↦ T.hit (RowCode.allUsers _ key) rich

theorem universal (q : Nat) (pos : 0 < a) :
    ∃ R : Rows q (RowCode.length q a), Enough a R := by
  obtain ⟨T⟩ := RowCode.exists_pick (RowCode.complete q) (by positivity) pos
  exact ⟨sampled T, sampled_enough T⟩

theorem dense {s : Finset (Slot q)} {v : Slot q → Bool}
    (width : s.card ≤ d)
    (works : ∀ b, Agrees s v b → ValidMask use k t ((suffix key mark cut).mask b)) :
    ¬ Sample.scarce (clipped mark cut (Grouping.allUsers m key).menu) k use t (2^d) := by
  have good : (adjustedTemplate mark cut (Grouping.allUsers m key)).Supports k use t d :=
    suffix_supports.mpr ⟨s,v,width,Grouping.stable_iff.mpr works⟩
  simpa only [clipped_template, Nat.one_mul] using good.not_scarce

theorem dense_of_labels {s : Finset (Slot q)} {v : Slot q → Bool}
    (width : s.card ≤ d) (labels : ∀ i, cut ≤ i.val → key i ∈ s)
    (pass : ValidMask use k t ((suffix key mark cut).mask v)) :
    ¬ Sample.scarce (clipped mark cut (Grouping.allUsers m key).menu) k use t (2^d) := by
  refine dense (v := v) width fun b agree ↦ ?_
  have same : (suffix key mark cut).mask b = (suffix key mark cut).mask v := by
    refine congrArg₂ Mask.mk rfl (funext fun i ↦ ?_)
    change ((suffix key mark cut).mask b).row i = ((suffix key mark cut).mask v).row i
    rw [Bool.eq_iff_iff, suffix_row, suffix_row]
    by_cases le : cut ≤ i.val
    · rw [agree _ (labels i le)]
    simp only [le, false_and]
  exact same.symm ▸ pass

variable {X : Type} {P : Suite} {n h : Nat}
    {D : Data (User m) (Draw P m q h) P n} {f : Transform (Draw P m q h) n}
    {A : Derived.Tagged P n m q} {start : Starts P m q} {B : Observers P n m q X}

def pool (key : X → Grouping.Labels q) (m : Nat) (x : X) := (Grouping.allUsers m (key x)).menu

def menus (R : Rows q L) (key : X → Grouping.Labels q) (m : Nat) (x : X) := R.menu m (key x)

theorem Enough.sufficient {R : Rows q L} (ok : Enough a R) (key : X → Grouping.Labels q) :
    Sufficient (abundant (pool key m) a k use) k (menus R key m) use :=
  fun z mark cut t _ _ rich ↦ ok (key z) mark cut k use t rich

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] {S : Sources P Unit}

theorem Enough.checked {R : Rows q L} (ok : Enough a R) {labels : X → Grouping.Labels q}
    (rich : Scored (abundant (pool labels m) a k use) k start B D f A S) :
    Checked (menus R labels m) use k start B D f A S :=
  (ok.sufficient labels).checked rich

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
