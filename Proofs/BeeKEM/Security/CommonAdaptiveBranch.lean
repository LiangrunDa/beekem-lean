module

public import Proofs.BeeKEM.Security.CommonAdaptiveInputs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

def Local (F : X → Component m q) (c : Inputs P m q h → X) : Prop :=
  ∀ i j, (F i).mask.row j = true → ∀ x y, Agree (F i).mask x y → c x = i → c y = i

def select (c : Inputs P m q h → X) : Branch P m q h X := fun x ↦ c (tape x)

def choose (c : Inputs P m q h → X) : RawPick P m q h X :=
  fun _ pool side ↦ c (experiment pool side)

def tagged (c : Tags P q → Inputs P m q h → X) : Branch P m q h X :=
  fun x ↦ c (Derived.tags x) (tape x)

def dispatch (c : Tags P q → Inputs P m q h → X) : FlexPick P m q h X :=
  fun j pool side aux ↦ c (Function.update (Derived.tags side) j aux) (experiment pool side)

variable {F : X → Component m q} {c : Inputs P m q h → X}
    {f : Tags P q → Inputs P m q h → X}

theorem Local.iff (ok : Local F c) (i : X) (j : Slot q) (on : (F i).mask.row j = true)
    {x y : Inputs P m q h} (agree : Agree (F i).mask x y) : c x = i ↔ c y = i :=
  ⟨ok i j on x y agree, ok i j on y x agree.symm⟩

theorem Local.stable (ok : Local F c) : Stable (select c) F := by
  intro i x
  by_cases on : ∃ j, (F i).mask.row j = true
  · obtain ⟨j, hj⟩ := on
    exact ok.iff i j hj (coins _ _)
  · rw [no_change _ on]

theorem Local.raw (ok : Local F c) (K : Keys P) : RawMatch (select c) F K (choose c) :=
  fun i j on _ w ↦ ok.iff i j on (reuse _ K j on w)

theorem tags_stable (ok : ∀ t, Local F (f t)) : Stable (tagged f) F :=
  fun i x ↦ (ok (Derived.tags x)).stable i x

theorem tags_match (ok : ∀ t, Local F (f t)) (K : Keys P) :
    FlexMatch (tagged f) F K (dispatch f) := by
  intro i j on n w
  simp only [dispatch, tagged, tags_eq (F i).mask K j w]
  exact (ok _).iff i j on (reuse _ K j on w)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
