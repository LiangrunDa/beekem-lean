module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Subview

variable {i j l : Slot q} {t : Transcript (User m)} {hh : 0 < h} {k : Nat}
    {a : Coord m q} {x b : User m} {c e d r w n : Nat}

open Proximity.Departures

variable {v : BeeKEM.Sample (User m) P} {s : View}

def Exposes (t : Transcript (User m)) (s : View) (c : Nat) (y : User m) : Prop :=
  ∃ j ∈ s, rotates t j = true ∧ c < j ∧
    (c ∉ t.dag.past j ∨ ∃ a ∈ s, a < c ∧ joins t a = some y ∧ a ∉ t.dag.past j)

noncomputable def departures (i : Slot q) (t : Transcript (User m)) : View := by
  classical
  let s := t.dag.atEvent (i.val+1)
  exact s.filter fun c ↦ ∃ y, leaves t c = some y ∧ Exposes t s c y

def Issuer (t : Transcript (User m)) (a : Nat) (u : User m) : Prop :=
  ∃ y, Roster.eventAt t.log a = some (.add u y)

def Prior (t : Transcript (User m)) (s : View) (c : Nat) (u : User m) : Prop :=
  ∃ a ∈ s, a < c ∧ Issuer t a u ∧ TogetherIn t.dag s a c ∧
    ∃ y, joins t a = some y ∧ leaves t c = some y ∧
      ∀ e ∈ s, a < e → e < c → leaves t e ≠ some y

noncomputable def invites (i : Slot q) (t : Transcript (User m)) : Finset (Nat × User m) := by
  classical
  exact (departures i t ×ˢ univ).filter fun z ↦ Prior t (t.dag.atEvent (i.val+1)) z.1 z.2

noncomputable def tally (i : Slot q) (t : Transcript (User m)) : Nat :=
  (departures i t).card + (invites i t).card

theorem departures_iff : c ∈ departures i t ↔ c ∈ t.dag.atEvent (i.val+1) ∧
    ∃ y, leaves t c = some y ∧ Exposes t (t.dag.atEvent (i.val+1)) c y := by
  classical
  simp only [departures,mem_filter]

variable (log : Roster.Aligned v t.dag t.log)
include log

theorem exposes_iff (sub : s ⊆ v.seen) : Proximity.Departures.Exposed v.net s c x ↔ Exposes t s c x := by
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  rw [rotates_eq log (sub hj),log.graph]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr Iff.rfl ?_
  exact exists_congr fun a ↦ and_congr_right fun ha ↦ and_congr_right fun _ ↦
    and_congr (joins_iff log (sub ha)) Iff.rfl

theorem remove_eq (mem : i.val+1 ∈ v.seen) :
    removed v.net (v.net.dag.atEvent (i.val+1)) = departures i t := by
  have sub := v.net.dag.event_subset v.closed mem
  ext c
  rw [mem_removed,departures_iff,← log.graph]
  exact and_congr_right fun hc ↦ exists_congr fun _ ↦
    and_congr (leaves_iff log (sub hc)) (exposes_iff log sub)

theorem issuer_iff (mem : e ∈ v.seen) (add : (v.net.msg e).Adds x) :
    (v.ops e).author = b ↔ Issuer t e b := by
  rw [Issuer,log.event mem]
  rw [(v.honest e mem).2] at add
  cases he : v.ops e <;> simp [he,Action.send,Action.author,Roster.erase,Message.Adds] at add ⊢

end Subview

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
