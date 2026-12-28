module

public import Proofs.BeeKEM.Security.CommonVisiblePrograms
public import Proofs.BeeKEM.Security.CommonAdaptiveBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Rows (P : Suite) (q h : Nat) := Slot q → KeyRow P h

def posted (x : Draw P m q h) : Rows P q h := fun i l ↦ table x (focus i l)

def supplied (j : Slot q) (pool : Index m q h → P.PK) (side : Draw P m q h)
    (now : KeyRow P h) : Rows P q h := fun i l ↦
  if i < j then pool (code m q h (focus i l))
  else if i = j then now l else posted side i l

theorem supplied_eq (N : Mask m q) (K : Keys P) (j : Slot q) (w : Sample P n m q h)
    {i : Slot q} (on : N.row i = true) :
    supplied j w.2 w.1.1.2.1.1 (keys w) i = posted (world N K j w) i := by
  funext l
  rw [supplied, posted]
  split
  · exact (name_old N K j w (a := focus i l) ‹i < j› on).symm
  · split
    · subst i
      exact congrArg Prod.fst (name_now N K j w on l).symm
    · exact congrArg Prod.fst (name_keep N K j w (s := i)
        (fun h ↦ ‹¬ i < j› h.1) ‹i ≠ j› l).symm

structure Inputs (P : Suite) (m q h : Nat) where
  privateView : Adaptive.Inputs P m q h
  publicView : Rows P q h

def tape (x : Draw P m q h) : Inputs P m q h := ⟨Adaptive.tape x, posted x⟩

def trial (now : KeyRow P h) (j : Slot q) (pool : Index m q h → P.PK)
    (side : Draw P m q h) : Inputs P m q h :=
  ⟨Adaptive.experiment pool side, supplied j pool side now⟩

def Agree (N : Mask m q) (x y : Inputs P m q h) : Prop :=
  Adaptive.Agree N x.privateView y.privateView ∧
    ∀ i, N.row i = true → x.publicView i = y.publicView i

theorem Agree.symm {N : Mask m q} {x y : Inputs P m q h} (ok : Agree N x y) :
    Agree N y x := ⟨ok.1.symm, fun i hi ↦ (ok.2 i hi).symm⟩

theorem recoin (N : Mask m q) (x : Draw P m q h) :
    Agree N (tape x) (tape (recoinAll N.allow x)) :=
  ⟨Adaptive.coins N x, fun _ _ ↦ rfl⟩

theorem reuse (N : Mask m q) (K : Keys P) (j : Slot q) (on : N.row j = true)
    (w : Sample P n m q h) :
    Agree N (trial (keys w) j w.2 w.1.1.2.1.1) (tape (world N K j w)) :=
  ⟨Adaptive.reuse N K j on w, fun _ hi ↦ supplied_eq N K j w hi⟩

def Local (F : X → Component m q) (c : Inputs P m q h → X) : Prop :=
  ∀ x y, Agree (F (c x)).mask x y → c x = c y

def select (c : Inputs P m q h → X) : Branch P m q h X := fun x ↦ c (tape x)

def choose (c : Inputs P m q h → X) : Original P m q h X :=
  fun now j pool side ↦ c (trial now j pool side)

def tagged (c : Tags P q → Inputs P m q h → X) : Branch P m q h X :=
  fun x ↦ c (Derived.tags x) (tape x)

def dispatch (c : Tags P q → Inputs P m q h → X) : Tagged P m q h X :=
  fun now j pool side aux ↦ c (Function.update (Derived.tags side) j aux) (trial now j pool side)

variable {F : X → Component m q} {c : Inputs P m q h → X}
    {f : Tags P q → Inputs P m q h → X}

theorem Local.iff (ok : Local F c) (i : X) {x y : Inputs P m q h}
    (agree : Agree (F i).mask x y) : c x = i ↔ c y = i := by
  constructor
  · rintro rfl
    exact (ok x y agree).symm
  · rintro rfl
    exact (ok y x agree.symm).symm

theorem Local.stable (ok : Local F c) : Stable (select c) F :=
  fun i x ↦ ok.iff i (recoin _ x)

theorem Local.raw (ok : Local F c) (K : Keys P) : RawReady (select c) F K (choose c) :=
  fun i j on _ w ↦ ok.iff i (reuse _ K j on w)

theorem tags_stable (ok : ∀ t, Local F (f t)) : Stable (tagged f) F :=
  fun i x ↦ (ok (Derived.tags x)).stable i x

theorem tags_match (ok : ∀ t, Local F (f t)) (K : Keys P) :
    FlexReady (tagged f) F K (dispatch f) := by
  intro i j on n w
  simp only [dispatch, tagged, tags_eq (F i).mask K j w]
  exact (ok _).iff i (reuse _ K j on w)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
