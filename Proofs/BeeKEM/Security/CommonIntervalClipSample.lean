module

public import Proofs.BeeKEM.Security.CommonIntervalClipRun
public import Proofs.BeeKEM.Security.CommonIntervalClipPick

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {X : Type} {P : Suite} {n m q h k w a : Nat} {use : Access m}

theorem RowCode.Renamed.pattern_eq {V : RowCode.Vectors q w} {C : Menu m q w}
    {key : Grouping.Labels q} (ok : RowCode.Renamed V C key) (s : RowCode q) :
    RowCode.pattern (RowCode.values C) s = RowCode.pattern V (s.pull key) := by
  funext i
  rw [RowCode.pattern, RowCode.values, ok i, RowCode.pattern, RowCode.pull_test]

def RowCode.Pick.rename {V : RowCode.Vectors q w} {C : Menu m q w}
    {key : Grouping.Labels q} (T : RowCode.Pick V a) (ok : RowCode.Renamed V C key) :
    RowCode.Pick (RowCode.values C) a where
  pos := T.pos
  seed := T.seed
  ok s := by rw [ok.pattern_eq]; exact T.ok _

namespace Auto

abbrev Picks (C : X → Menu m q w) (a : Nat) :=
  ∀ z, RowCode.Pick (RowCode.values (C z)) a

variable {C : X → Menu m q w}

theorem picks (C : X → Menu m q w) (pos : 0 < a) : Nonempty (Picks C a) :=
  ⟨fun z ↦ Classical.choice (RowCode.exists_pick _ ((Nat.zero_le _).trans_lt
    (C z).fallback.isLt) pos)⟩

def Picks.shared {V : RowCode.Vectors q w} {key : X → Grouping.Labels q}
    (T : RowCode.Pick V a) (ok : ∀ z, RowCode.Renamed V (C z) (key z)) : Picks C a :=
  fun z ↦ T.rename (ok z)

def Picks.groups (T : RowCode.Pick (RowCode.complete q) a) (m : Nat)
    (key : X → Grouping.Labels q) :
    Picks (fun z ↦ (Grouping.allUsers m (key z)).menu) a :=
  shared T fun z ↦ RowCode.allUsers m (key z)

variable (R : Picks C a)

def Picks.menus : X → Menu m q (RowCode.length q a) := fun z ↦ (R z).menu (C z)

theorem Picks.enough : Sufficient (abundant C a k use) k R.menus use :=
  fun z _ _ _ _ _ dense ↦ (R z).hit (RowCode.self (C z)) dense

theorem Picks.unconditional : Unconditional (abundant C a k (all m)) k R.menus :=
  fun z _ _ _ _ dense ↦ (R z).hit (RowCode.self (C z)) dense

variable {mark : Starts P m q} {B : Observers P n m q X}
    {D : Data (User m) (Draw P m q h) P n} {f : Transform (Draw P m q h) n}
    {A : Derived.Tagged P n m q}

theorem Picks.from_original {x : Draw P m q h} {t : Transcript (User m)}
    (yes : offers R.menus use k mark B D f A x t) :
    offers C use k mark B D f A x t := by
  let u := Derived.tags x
  let p := summary (mark u) (B u) D f x k (A u)
  exact (R p.1).sound (C := C p.1) yes

theorem offers_iff_abundant (x : Draw P m q h) (t : Transcript (User m)) :
    offers C use k mark B D f A x t ↔ meets (abundant C w k use) k mark B D f A x t := by
  let u := Derived.tags x
  let p := summary (mark u) (B u) D f x k (A u)
  exact hit_iff.trans (Submenu.chosen_iff (clipped (mark u) p.2 (C p.1)) k use t)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] {S : Sources P Unit}

theorem Picks.checked (ok : Scored (abundant C a k use) k mark B D f A S) :
    Checked R.menus use k mark B D f A S := R.enough.checked ok

theorem Picks.expected_le :
    expected R.menus k mark B D f A S ≤ exceptions (abundant C a k (all m)) k mark B D f A S :=
  R.unconditional.expected_le

end Auto

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
