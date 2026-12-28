module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoPeople

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

variable {i : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P} {x : User m}

def affects (t : Transcript (User m)) (x : User m) (j a : Nat) : Prop :=
  leaves t a = some x ∨ ∃ b ∈ t.dag.past j, a < b ∧ joins t b = some x

def SeesMember (i : Slot q) (t : Transcript (User m)) (x : User m) : Prop :=
  let s := t.dag.atEvent (i.val+1)
  ∀ j ∈ s, ∀ u, Roster.eventAt t.log j = some (.update u) → u ≠ x →
    Roster.active t.dag t.log j x = true →
    ∀ a ∈ s, a < j → joins t a ≠ some u → leaves t a ≠ some u →
      changed t s j a → affects t x j a → a ∈ t.dag.past j

def LocalPeers (i : Slot q) (t : Transcript (User m)) := ∀ x, SeesMember i t x

theorem SeesPeers.localPeers (vis : SeesPeers i t) : LocalPeers i t :=
  fun _ j hj u up _ _ a ha lt add del ch _ ↦ vis j hj u up a ha lt add del ch

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
include log mem

local notation "view" => v.net.dag.atEvent (i.val+1)

theorem affects_iff {j a : Nat} (hj : j ∈ (view)) (ha : a ∈ (view)) :
    Proximity.Affects v.net x j a ↔ affects t x j a := by
  have sub := v.net.dag.event_subset v.closed mem
  unfold affects
  rw [← log.graph]
  exact or_congr (leaves_iff log (sub ha)) (exists_congr fun b ↦ and_congr_right fun hb ↦
    and_congr Iff.rfl (joins_iff log (v.closed j (sub hj) hb)))

theorem sees_member_iff : SeesMember i t x ↔ Proximity.SeesFor v.net x (view) := by
  have sub := v.net.dag.event_subset v.closed mem
  unfold SeesMember
  simp only [← log.graph]
  constructor
  · intro yes j hj u path ds sent ne live a ha lt fixed ch aff
    have active := (log.active_iff (sub hj)).mpr live
    rw [← log.graph] at active
    exact yes j hj u ((sent_iff log mem hj).mpr ⟨path,ds,sent⟩) ne active a ha lt
      (mt (joins_iff log (sub ha)).mpr fixed.1) (mt (leaves_iff log (sub ha)).mpr fixed.2)
      ((changed_iff log mem ha).mp ch) ((affects_iff log mem hj ha).mp aff)
  intro yes j hj u event ne active a ha lt noAdd noDel ch aff
  obtain ⟨path,ds,sent⟩ := (sent_iff log mem hj).mp event
  rw [log.graph] at active
  exact yes j hj u path ds sent ne ((log.active_iff (sub hj)).mp active) a ha lt
    ⟨mt (joins_iff log (sub ha)).mp noAdd,mt (leaves_iff log (sub ha)).mp noDel⟩
    ((changed_iff log mem ha).mpr ch) ((affects_iff log mem hj ha).mpr aff)

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
