module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoController
public import Proofs.BeeKEM.Security.SelectLevelsRecentRoster
public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

variable {i : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}

def people (i : Slot q) (t : Transcript (User m)) : Finset (User m) :=
  univ.filter fun x ↦ Roster.creator t.dag t.log (i.val+1) = some x ∨
    some x ∈ (t.dag.atEvent (i.val+1)).image (joins t)

theorem people_le (i : Slot q) (t : Transcript (User m)) : (people i t).card ≤ m+1 := by
  simpa only [card_univ,User,Fintype.card_fin] using card_le_card (subset_univ (people i t))

def changed (t : Transcript (User m)) (s : View) (i j : Nat) : Prop :=
  (∃ y, leaves t j = some y) ∨
    ∃ k ∈ s, j < k ∧ k < i ∧ ∃ y, joins t j = some y ∧ leaves t k = some y

def SeesPeers (i : Slot q) (t : Transcript (User m)) : Prop :=
  let s := t.dag.atEvent (i.val+1)
  ∀ j ∈ s, ∀ u, Roster.eventAt t.log j = some (.update u) →
    ∀ a ∈ s, a < j → joins t a ≠ some u → leaves t a ≠ some u →
      changed t s j a → a ∈ t.dag.past j

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
include log mem

local notation "view" => v.net.dag.atEvent (i.val+1)

theorem people_within : Proximity.Within v.net (view) (people i t) := by
  have sub := v.net.dag.event_subset v.closed mem
  refine ⟨mem_filter.mpr ⟨mem_univ _,.inl (log.creator mem)⟩,?_⟩
  intro j hj x add
  exact mem_filter.mpr ⟨mem_univ _,.inr (mem_image.mpr ⟨j,
    by rw [← log.graph]; exact hj,(joins_iff log (sub hj)).mp add⟩)⟩

theorem members_people : members i t ⊆ people i t := by
  intro x hx
  exact (people_within log mem).member v.honest (v.net.dag.event_subset v.closed mem)
    ((member_iff log mem).mp hx)

theorem changed_iff {j a : Nat} (ha : a ∈ (view)) :
    Proximity.Changed v.net (view) j a ↔ changed t (view) j a := by
  have sub := v.net.dag.event_subset v.closed mem
  refine or_congr (exists_congr fun _ ↦ leaves_iff log (sub ha))
    (exists_congr fun k ↦ and_congr_right fun hk ↦ ?_)
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr (joins_iff log (sub ha)) (leaves_iff log (sub hk))

theorem sent_iff {j : Nat} (hj : j ∈ (view)) {u : User m} :
    Roster.eventAt t.log j = some (.update u) ↔ ∃ path ds, v.net.msg j = .update u path ds := by
  have sub := v.net.dag.event_subset v.closed mem
  rw [log.event (sub hj),(v.honest _ (sub hj)).2]
  constructor
  · intro event
    cases act : v.ops j <;> simp [act,Roster.erase] at event
    rw [event]
    exact ⟨_,_,rfl⟩
  rintro ⟨_,_,sent⟩
  cases act : v.ops j <;> simp [act,Action.send] at sent
  rw [sent.1]
  rfl

theorem sees_iff : SeesPeers i t ↔ Proximity.SeesChanges v.net (view) := by
  have sub := v.net.dag.event_subset v.closed mem
  unfold SeesPeers
  simp only [← log.graph]
  constructor
  · intro yes j hj u path ds sent a ha lt fixed non
    exact yes j hj u ((sent_iff log mem hj).mpr ⟨path,ds,sent⟩) a ha lt
      (mt (joins_iff log (sub ha)).mpr fixed.1) (mt (leaves_iff log (sub ha)).mpr fixed.2)
      ((changed_iff log mem ha).mp non)
  intro yes j hj u event a ha lt noAdd noDel non
  obtain ⟨path,ds,sent⟩ := (sent_iff log mem hj).mp event
  exact yes j hj u path ds sent a ha lt
    ⟨mt (joins_iff log (sub ha)).mp noAdd,mt (leaves_iff log (sub ha)).mp noDel⟩
    ((changed_iff log mem ha).mpr non)

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
