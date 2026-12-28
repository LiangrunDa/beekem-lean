module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanOrigin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {hh : 0 < h} {x : Draw P m q h} {b u : User m} {τ : Tape P}
    {c j l d e : Nat} {i : Slot q} {p r : P.PK} {a : Coord m q}

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "rootKey" => τ.key (Tree.depth (v.net.materialize (v.net.dag.past (i.val+1))))
local notation "netPath" => Security.Route (broadcasts v.net v.seen)
local notation "M" => Lineage.plan q hh v (i.val+1)

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (sent : v.ops (i.val+1) = .update u τ)
include log mem alloc inj sent

theorem missing_loss (start : Begins v.net v.seen b p r) (own : HasPersonal v.net v.seen b p)
    (route : (netPath) r (rootKey)) (missing : (tree).key b ≠ some p) :
    ∃ j ∈ (view), Proximity.Loss v.net (view) j ∧ Alert i t j b ∧ (v.net.materialize (v.net.dag.past j)).key b = some p ∧
      ∃ z ∈ (v.net.msg j).versions, (netPath) r z.pk ∧ (netPath) z.pk (rootKey) := by
  by_contra off
  have sub := v.net.dag.event_subset v.closed mem
  apply missing
  suffices Proximity.CarriesVia v.net v.seen b p r (rootKey) (view) from
    this.current v.honest (separated_keys alloc inj) (causal_keys alloc inj)
      v.closed mem sent rfl start own route
  refine Proximity.transfer_loss v.honest sub
    (fun m ↦ ∃ z ∈ m.layers, (netPath) r z.pk ∧ (netPath) z.pk (rootKey)) ?_
  intro j hj loss w path ds up ne leaf used c hc lt fixed ch aff
  by_contra no
  obtain ⟨z,hz,first,last⟩ := used
  apply off
  refine ⟨j,hj,loss,?_,leaf,z,by rwa [up,Message.versions],first,last⟩
  have active := (log.active_iff (sub hj)).mpr (show (v.net.materialize (v.net.dag.past j)).Member b
    from ⟨p,leaf⟩)
  rw [← log.graph] at active
  simp only [Alert,← log.graph]
  exact ⟨hj,w,(sent_iff log mem hj).mpr ⟨path,ds,up⟩,ne,active,c,hc,lt,
    mt (joins_iff log (sub hc)).mpr fixed.1,mt (leaves_iff log (sub hc)).mpr fixed.2,
    (changed_iff log mem hc).mp ch,(affects_iff log mem hj hc).mp aff,no⟩

theorem missing_via (start : Begins v.net v.seen b p r) (own : HasPersonal v.net v.seen b p)
    (route : (netPath) r (rootKey)) (missing : (tree).key b ≠ some p) :
    ∃ j ∈ (view), Alert i t j b ∧ (v.net.materialize (v.net.dag.past j)).key b = some p ∧
      ∃ z ∈ (v.net.msg j).versions, (netPath) r z.pk ∧ (netPath) z.pk (rootKey) := by
  obtain ⟨j,hj,_,hit⟩ := missing_loss log mem alloc inj sent start own route missing
  exact ⟨j,hj,hit⟩

theorem outside (on : a ∈ chosen (M)) (miss : a ∉ roster i t) :
    ∃ b, HasPersonal v.net v.seen b (table x (Lineage.leafAddress hh a)) ∧
      (netPath) (table x (Lineage.leafAddress hh a)) (rootKey) ∧
      (tree).key b ≠ some (table x (Lineage.leafAddress hh a)) := by
  obtain ⟨s,path,addr⟩ := Lineage.leaf_reserved alloc mem sent (mem_chosen.mp on)
  obtain ⟨p,issued,route⟩ := path.to_root v.closed v.honest mem sent
  obtain ⟨source,place',eq⟩ := alloc.lookup issued
  have same := Option.some.inj (place'.symm.trans addr)
  rw [← same,eq]
  cases s with
  | person b idx =>
    refine ⟨b,⟨idx,issued.1,issued.2⟩,route,?_⟩
    intro leaf
    exact miss (mem_image.mpr ⟨b,(member_iff log mem).mpr ⟨p,leaf⟩,
      Lineage.leaf_injective (hh := hh) ((inj ((member_key log mem alloc leaf).trans eq.symm)).trans same)⟩)
  | spare =>
    rw [place] at addr
    split at addr <;> cases a <;> simp [Lineage.leafAddress,spare,init,focus] at addr
  | layer =>
    obtain ⟨_,_,_,lt,_⟩ := issued.2.issuer v.honest issued.1
    have zero := Lineage.altitude_of_place addr
    have lo : Lineage.altitude (Lineage.leafAddress hh a) = 0 := by cases a <;> rfl
    rw [lo,Security.Slot.height] at zero
    omega

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
