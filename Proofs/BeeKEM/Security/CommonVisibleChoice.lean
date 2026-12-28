module

public import Proofs.BeeKEM.Security.CommonVisibleOrder
public import Proofs.BeeKEM.Security.CommonVisibleFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (F : X → Component m q) (sel : Table P m q h → X)

def layout : Layout P m q h := fun t ↦ (F (sel t)).mask

def report (d : Nat) (x : Inputs P m q h) : X :=
  sel (recover (layout F sel) x d)

def fromTable : Branch P m q h X := fun x ↦ sel (table x)

def withTags (send : Tags P q → Table P m q h → X) : Branch P m q h X :=
  fun x ↦ send (Derived.tags x) (table x)

def earlier (d : Nat) : Prop :=
  ∃ order, Ordered (layout F sel) order d

theorem public_stable : Stable (fromTable sel) F := fun _ _ ↦ Iff.rfl

theorem withTags_stable (send : Tags P q → Table P m q h → X) :
    Stable (withTags send) F := fun _ _ ↦ Iff.rfl

variable {F sel} {d : Nat}

theorem earlier.local_report (ok : earlier F sel d) : Local F (report F sel d) := by
  obtain ⟨_,order⟩ := ok
  intro x y agree
  exact congrArg sel (order.local_eq x y agree)

theorem earlier.report_real (ok : earlier F sel d) (x : Draw P m q h) :
    report F sel d (tape x) = sel (table x) := by
  obtain ⟨_,order⟩ := ok
  exact congrArg sel (order.real x)

theorem earlier.raw (ok : earlier F sel d) (K : Keys P) :
    RawReady (fromTable sel) F K (choose (report F sel d)) := by
  rw [show fromTable sel = select (report F sel d) from funext fun x ↦ (ok.report_real x).symm]
  exact ok.local_report.raw K

theorem earlier.flex {send : Tags P q → Table P m q h → X}
    (ok : ∀ t, earlier F (send t) d) (K : Keys P) :
    FlexReady (withTags send) F K (dispatch (fun t ↦ report F (send t) d)) := by
  have eq : withTags send = tagged (fun t ↦ report F (send t) d) :=
    funext fun x ↦ ((ok _).report_real x).symm
  rw [eq]
  exact tags_match (fun t ↦ (ok t).local_report) K

variable (J : X → Design m q k L M) (d : Nat)

def rawChoices (sel : Table P m q h → X) (r : Fin L) : Original P m q h X :=
  choose (report (branch J r) sel d)

def flexChoices (send : Tags P q → Table P m q h → X) (r : Fin L) : Tagged P m q h X :=
  dispatch (fun t ↦ report (branch J r) (send t) d)

theorem raw_uniform (sel : Table P m q h → X) : Uniform (fromTable sel) J :=
  fun _ ↦ public_stable _ _

theorem flex_uniform (send : Tags P q → Table P m q h → X) : Uniform (withTags send) J :=
  fun _ ↦ withTags_stable _ _

theorem raw_choices (sel : Table P m q h → X)
    (order : ∀ r, earlier (branch J r) sel d) (K : Keys P) :
    ∀ r, RawReady (fromTable sel) (branch J r) K (rawChoices J d sel r) :=
  fun r ↦ (order r).raw K

theorem flex_choices (send : Tags P q → Table P m q h → X)
    (order : ∀ r t, earlier (branch J r) (send t) d) (K : Keys P) :
    ∀ r, FlexReady (withTags send) (branch J r) K (flexChoices J d send r) :=
  fun r ↦ earlier.flex (order r) K

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
