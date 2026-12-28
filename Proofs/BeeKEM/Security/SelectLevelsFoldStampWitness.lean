module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampMarked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {i : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {a : Coord m q} {x : Draw P m q h} {u b : User m} {τ : Tape P}
    {p : P.PK} {j : Nat}

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
include log alloc inj

theorem atSend_eq (hj : j ∈ v.seen)
    (leaf : (v.net.materialize (v.net.dag.past j)).key b = some p)
    (key : table x (Lineage.leafAddress hh a) = p) : atSend q t (j,b) = a := by
  obtain ⟨idx,cur,tag⟩ := log.current_index hj leaf
  apply Lineage.leaf_injective (hh := hh)
  apply inj
  simp only [atSend,tag,Option.getD_some,address_personal,key]
  exact (alloc.leaf b idx p (issued_subset _ _ (v.closed _ hj) cur.issued) cur.key).symm

include mem

local notation "view" => v.net.dag.atEvent (i.val+1)

theorem sees_key (sentOp : v.ops (i.val+1) = .update u τ)
    (off : ∀ l, 1 < (Lineage.plan q hh v (i.val+1)).keep l → ¬ Link i t l a)
    (key : table x (Lineage.leafAddress hh a) = p) : Proximity.SeesKey v.net v.seen b p
      (τ.key (v.net.materialize (v.net.dag.past (i.val+1))).depth) (view) := by
  have sub := v.net.dag.event_subset v.closed mem
  intro j hj w path ds sent ne leaf used c hc lt fixed ch aff
  by_contra no
  obtain ⟨z,hz,route⟩ := used
  have two := reaches_two mem alloc inj sentOp (sub hj)
    (by rw [sent,Message.versions]; exact hz) route
  apply off _ two
  unfold Link
  rw [alloc.bound.number (sub hj)]
  refine ⟨b,?_,atSend_eq log alloc inj (sub hj) leaf key⟩
  have active := (log.active_iff (sub hj)).mpr (show (v.net.materialize (v.net.dag.past j)).Member b
    from ⟨p,leaf⟩)
  rw [← log.graph] at active
  simp only [Alert,← log.graph]
  exact ⟨hj,w,(sent_iff log mem hj).mpr ⟨path,ds,sent⟩,ne,active,c,hc,lt,
    mt (joins_iff log (sub hc)).mpr fixed.1,mt (leaves_iff log (sub hc)).mpr fixed.2,
    (changed_iff log mem hc).mp ch,(affects_iff log mem hj hc).mp aff,no⟩

theorem link_of_chosen (sent : v.ops (i.val+1) = .update u τ)
    (on : a ∈ chosen (Lineage.plan q hh v (i.val+1))) (miss : a ∉ roster i t) :
    ∃ l, 1 < (Lineage.plan q hh v (i.val+1)).keep l ∧ Link i t l a := by
  by_contra! off
  obtain ⟨s,path,addr⟩ := Lineage.leaf_reserved alloc mem sent (mem_chosen.mp on)
  obtain ⟨p,issued,_⟩ := path.to_root v.closed v.honest mem sent
  cases s with
  | person b idx =>
    have eq : personal q hh b (Archive.entry v.net idx) = Lineage.leafAddress hh a :=
      Option.some.inj addr
    have key : table x (Lineage.leafAddress hh a) = p := by
      rw [← eq]
      exact (alloc.leaf _ _ _ issued.1 issued.2).symm
    have now := sees_key (b := b) log mem alloc inj sent off key
    have leaf := now.current v.honest (separated_keys alloc inj) (causal_keys alloc inj)
      v.closed mem sent rfl path issued.2
    exact miss (mem_image.mpr ⟨b,(member_iff log mem).mpr ⟨p,leaf⟩,
      Lineage.leaf_injective (hh := hh) (inj ((member_key log mem alloc leaf).trans key.symm))⟩)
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
