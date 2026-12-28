module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesPrice
public import Proofs.BeeKEM.Security.PhaseRenewBranchFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

open Renew (Tables policies)
open Renew.BranchRule (Approved)
open Wide.Select.Lottery (RawPolicy FlexPolicy)

def table (m q c : Nat) : Renew.Table m q where
  cut := ⟨min c (q+1),Nat.lt_succ_of_le (min_le_right _ _)⟩
  slots := Vector.replicate (m+1) (some ⟨1,by omega⟩)

theorem table_policy {c : Nat} (room : c ≤ q+1) :
    (table m q c).policy = policy m c := by
  simp [table,Renew.Table.policy,policy,min_eq_left room]
  funext x
  exact congrArg (Option.map Fin.val) (Vector.getElem_replicate x.isLt)

theorem Program.cut_le_budget (A : Program P n m) : base A.xs ≤ A.budget := by
  unfold base Program.budget cost
  omega

section

variable {P : Nat → Suite} {n m q c u : Nat → Nat}

abbrev Raw (P : Nat → Suite) (n m : Nat → Nat) := ∀ z, Program (P z) (n z) (m z)
abbrev Flex (P : Nat → Suite) (n m q : Nat → Nat) :=
  ∀ z, (Wide.Slot (q z) → (P z).PK) → Tick (Program (P z) (n z) (m z))

abbrev States (P : Nat → Suite) (n m : Nat → Nat) := fun z ↦ Cursor (P z) (n z) (m z)

def tables (m q c : Nat → Nat) : Tables m q := fun z _ ↦ table (m z) (q z) (c z)

def cut (A : Raw P n m) (z : Nat) := base (A z).xs

def plain (A : Raw P n m) : Actor.Original P n m (States P n m) :=
  fun z ↦ (A z).machine

def tagged (B : Flex P n m q) : Actor.DerivedCode P n m q (States P n m) :=
  fun z t ↦ let choice := B z t; ⟨choice.value.machine,choice.steps+3⟩

def rawPlayer (A : Raw P n m) : Actors P n m := fun z ↦ (A z).player

def flexPlayer (B : Flex P n m q) : Derived.Actors P n m q := fun z t ↦ (B z t).value.player

def RawFits (A : Raw P n m) (q u : Nat → Nat) : Prop :=
  ∀ z, (A z).Within (q z+1) (u z)

def FlexFits (B : Flex P n m q) (c u : Nat → Nat) : Prop :=
  ∀ z tag, (B z tag).steps ≤ u z ∧ (B z tag).value.Within (q z+1) (u z) ∧
    base (B z tag).value.xs = c z

variable {A : Raw P n m} {B : Flex P n m q}

theorem RawFits.value (ok : RawFits A q u) :
    Actor.originals q (plain A) = rawPlayer A :=
  funext fun z ↦ (A z).machine_player (ok z).1

theorem FlexFits.value (ok : FlexFits B c u) :
    Actor.tagged (tagged B) = flexPlayer B :=
  funext fun z ↦ funext fun t ↦ (B z t).value.machine_player (ok z t).2.1.1

theorem RawFits.permitted (ok : RawFits A q u) (pq : PolyBound q) (pu : PolyBound u)
    {Y : RawPolicy P n m (States P n m)} (actor : Y.player (plain A)) :
    RawPolicy.Allowed Y q (plain A) :=
  ⟨actor,_,price_poly (pq.add (PolyBound.const 1)) pu,fun z ↦ (ok z).actor⟩

theorem FlexFits.permitted (ok : FlexFits B c u) (pq : PolyBound q) (pu : PolyBound u)
    {Y : FlexPolicy P n m q (States P n m)} (actor : Y.player (tagged B)) :
    FlexPolicy.Allowed Y (tagged B) := by
  refine ⟨actor,_,price_poly (pq.add (PolyBound.const 1)) pu,?_⟩
  intro z t
  obtain ⟨cheap,bounded,_⟩ := ok z t
  refine ⟨?_,bounded.actor⟩
  change (B z t).steps+3 ≤ price (q z+1) (u z)
  unfold price
  omega

theorem RawFits.approved (ok : RawFits A q u) :
    Approved (q := q) (policies (tables m q (cut A)))
      (fun z _ ↦ Actor.originals q (plain A) z) := by
  rw [ok.value]
  intro z k _ _
  have room := (A z).cut_le_budget.trans (ok z).1
  rw [policies,tables,cut,table_policy room]
  exact (A z).approved

theorem FlexFits.approved (ok : FlexFits B c u) :
    Approved (policies (tables m q c)) (Actor.tagged (tagged B)) := by
  rw [ok.value]
  intro z k _ t
  obtain ⟨_,bounded,eq⟩ := ok z t
  have room := (B z t).value.cut_le_budget.trans bounded.1
  rw [policies,tables,←eq,table_policy room]
  exact (B z t).value.approved

end

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
