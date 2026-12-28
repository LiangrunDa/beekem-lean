module

public import Proofs.BeeKEM.Security.CommonAutoExpected
public import Proofs.BeeKEM.Security.CommonIntervalClipLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {X : Type} {P : Suite} {n m q h k L M d w a : Nat} {use : Access m}

abbrev Criterion (X : Type) (m : Nat) :=
  X → (User m → Bool) → Nat → Transcript (User m) → Prop

variable (H : Criterion X m) (k : Nat)
    (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

def meets (x : Draw P m q h) (t : Transcript (User m)) : Prop :=
  let tag := Derived.tags x
  let p := summary (mark tag) (B tag) D f x k (A tag)
  H p.1 (mark tag) p.2 t

def Sufficient (C : X → Menu m q L) (use : Access m) : Prop :=
  ∀ z start cut t, Timing.Actual t.dag t.log → BeePred t.dag k t.log →
    H z start cut t → Hit (C z) start cut k use t

def Unconditional (C : X → Menu m q L) : Prop :=
  ∀ z start cut t, Timing.Actual t.dag t.log →
    H z start cut t → Hit (C z) start cut k (all m) t

section Offers

variable {H k mark B D f A}
    {C : X → Menu m q L} {x : Draw P m q h} {t : Transcript (User m)}

theorem Sufficient.offers (ok : Sufficient H k C use)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (meet : meets H k mark B D f A x t) :
    Auto.offers C use k mark B D f A x t :=
  ok _ _ _ t log safe meet

end Offers

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

def Scored : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t → meets H k mark B D f A x t

noncomputable def exceptions : ℝ :=
  (law (draws S m q h) (uniform n)).real
    (Census.test D f A k (fun x t ↦ ¬ meets H k mark B D f A x t) false)

variable {H k mark B D f A S} {C : X → Menu m q L}

theorem Sufficient.checked (ok : Sufficient H k C use) (good : Scored H k mark B D f A S) :
    Checked C use k mark B D f A S := by
  refine good.mono fun ω test y score ↦ ?_
  exact ok.offers (Timing.actual_derived D k (ω,y) (fun _ ↦ false)
    (A (Derived.tags ω)) f) score.1 (test y score)

theorem Unconditional.sufficient (ok : Unconditional H k C) : Sufficient H k C (all m) :=
  fun z start cut t log _ ↦ ok z start cut t log

theorem Unconditional.expected_le (ok : Unconditional H k C) :
    expected C k mark B D f A S ≤ exceptions H k mark B D f A S := by
  refine measureReal_mono ?_
  intro ω fail test
  exact fail (ok _ _ _ _ (Timing.actual_derived D k ω (fun _ ↦ false)
    (A (Derived.tags ω.1)) f) test)

variable (F : X → Template m q L w) (key : X → Grouping.Labels q)

def grids (T : Grid.Table w d) : X → Menu m q (Grid.width L w d) :=
  fun z ↦ Grid.menu (F z) T

def stable (d k : Nat) (use : Access m) : Criterion X m :=
  fun z start cut t ↦ Supports (F z) start cut d k use t

theorem stable_unconditional (T : Grid.Table w d) :
    Unconditional (stable F d k (all m)) k (grids F T) :=
  fun _ _ _ _ _ ok ↦ ok.hit T

theorem stable_checked (T : Grid.Table w d)
    (ok : Scored (stable F d k use) k mark B D f A S) :
    Checked (grids F T) use k mark B D f A S :=
  Sufficient.checked (fun _ _ _ _ _ _ pass ↦ pass.hit T) ok

def abundant (C : X → Menu m q L) (a k : Nat) (use : Access m) : Criterion X m :=
  fun z start cut t ↦ ¬ Sample.scarce (clipped start cut (C z)) k use t a

theorem dense_unconditional (wires : ∀ z, (F z).Wired) (T : Grid.Table w (Pins.pinBudget a)) :
    Unconditional (abundant (fun z ↦ (F z).menu) a k (all m)) k (grids F T) :=
  fun z _ _ _ _ ok ↦ (Supports.of_dense (wires z) ok).hit T

theorem dense_checked (wires : ∀ z, (F z).Wired) (T : Grid.Table w (Pins.pinBudget a))
    (ok : Scored (abundant (fun z ↦ (F z).menu) a k use) k mark B D f A S) :
    Checked (grids F T) use k mark B D f A S :=
  Sufficient.checked (fun z _ _ _ _ _ pass ↦ (Supports.of_dense (wires z) pass).hit T) ok

def branches (m : Nat) (T : Grid.Table (q+1) d) : X → Menu m q (Grid.width 1 (q+1) d) :=
  grids (fun z ↦ Grouping.allUsers m (key z)) T

def scheduled (d : Nat) (use : Access m) : Criterion X m :=
  fun z start cut t ↦ Schedule (key z) start cut d use t

theorem scheduled_sufficient (T : Grid.Table (q+1) d) :
    Sufficient (scheduled key d use) k (branches key m T) use :=
  fun _ _ _ _ log safe ok ↦ ok.hit log safe T

theorem scheduled_checked (T : Grid.Table (q+1) d)
    (ok : Scored (scheduled key d use) k mark B D f A S) :
    Checked (branches key m T) use k mark B D f A S :=
  (scheduled_sufficient key T).checked ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
