module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanMissing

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

def Crossing (v : BeeKEM.Sample (User m) P) (i : Slot q) (t : Transcript (User m))
    (p goal : P.PK) (j : Nat) : Prop :=
  (∃ y, Alert i t j y) ∧ ∃ z ∈ (v.net.msg j).versions,
    Security.Route (broadcasts v.net v.seen) p z.pk ∧
    Security.Route (broadcasts v.net v.seen) z.pk goal

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "rootKey" => τ.key (Tree.depth (v.net.materialize (v.net.dag.past (i.val+1))))
local notation "netPath" => Security.Route (broadcasts v.net v.seen)
local notation "M" => Lineage.plan q hh v (i.val+1)

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (sent : v.ops (i.val+1) = .update u τ)
include log mem alloc inj sent

theorem last_current_of_loss (here : j ∈ (view)) (cross : Crossing v i t p (rootKey) j)
    (latest : ∀ l ∈ (view), Proximity.Loss v.net (view) l → Crossing v i t p (rootKey) l → l ≤ j) :
    Sum.inr (Repeated.slot q j) ∈ roster i t := by
  obtain ⟨_,z,hz,path,route⟩ := cross
  obtain ⟨d,atD⟩ := List.mem_iff_getElem?.mp hz
  have sub := v.net.dag.event_subset v.closed mem
  have src : IssuedAt v.net v.ops v.seen z.pk (.layer j d) := ⟨sub here,z,atD,rfl⟩
  obtain ⟨b,σ,up,_⟩ := src.2.issuer v.honest src.1
  have start := begins_version alloc inj src up
  have base : IssuedAt v.net v.ops v.seen (σ.key 0) (.person b (j+1)) :=
    issued_pathSlot v.honest src.1 up (Nat.zero_le _)
  have own : HasPersonal v.net v.seen b (σ.key 0) := ⟨_,base.1,base.2⟩
  have leaf : (tree).key b = some (σ.key 0) := by
    by_contra missing
    obtain ⟨l,hl,loss,alarm,_,w,hw,first,last⟩ :=
      missing_loss log mem alloc inj sent start own route missing
    have le := latest l hl loss ⟨⟨b,alarm⟩,w,hw,path.trans first,last⟩
    obtain ⟨e,atE⟩ := List.mem_iff_getElem?.mp hw
    have dst : IssuedAt v.net v.ops v.seen w.pk (.layer l e) := ⟨sub hl,w,atE,rfl⟩
    rcases mem_insert.mp (version_after alloc inj src dst first) with eq|prev
    · subst l
      obtain ⟨y,row,ne,_⟩ := alarm.2
      rw [log.event src.1,up,Roster.erase] at row
      exact ne (Roster.Event.update.inj (Option.some.inj row)).symm
    exact (v.net.dag.ranked prev).not_ge le
  refine mem_image.mpr ⟨b,(member_iff log mem).mpr ⟨_,leaf⟩,Lineage.leaf_injective (hh := hh)
    (inj ?_)⟩
  rw [member_key log mem alloc leaf,(alloc.row j src.1 b σ up).2]
  simp only [tape,dite_eq_left hh,Lineage.leafAddress]

theorem last_current (here : j ∈ (view)) (cross : Crossing v i t p (rootKey) j)
    (latest : ∀ l ∈ (view), Crossing v i t p (rootKey) l → l ≤ j) :
    Sum.inr (Repeated.slot q j) ∈ roster i t :=
  last_current_of_loss log mem alloc inj sent here cross (fun l hl _ ↦ latest l hl)

theorem last_loss (on : a ∈ chosen (M)) (miss : a ∉ roster i t) :
    ∃ j ∈ (view), Sum.inr (Repeated.slot q j) ∈ roster i t ∧ Proximity.Loss v.net (view) j ∧
      Crossing v i t (table x (Lineage.leafAddress hh a)) (rootKey) j := by
  classical
  obtain ⟨b,own,route,missing⟩ := outside log mem alloc inj sent on miss
  obtain ⟨j,hj,loss,alarm,_,z,hz,path,last⟩ := missing_loss log mem alloc inj sent
    (.personal (separated_keys alloc inj) own) own route missing
  let rows := (view).filter fun l ↦ Proximity.Loss v.net (view) l ∧
    Crossing v i t (table x (Lineage.leafAddress hh a)) (rootKey) l
  have nonempty : rows.Nonempty := ⟨j,mem_filter.mpr ⟨hj,loss,⟨b,alarm⟩,z,hz,path,last⟩⟩
  obtain ⟨mem',lost,cross⟩ := mem_filter.mp (rows.max'_mem nonempty)
  exact ⟨_,mem',last_current_of_loss log mem alloc inj sent mem' cross
    (fun l hl hloss yes ↦ rows.le_max' _ (mem_filter.mpr ⟨hl,hloss,yes⟩)),lost,cross⟩

theorem last_crossing (on : a ∈ chosen (M)) (miss : a ∉ roster i t) :
    ∃ j ∈ (view), Sum.inr (Repeated.slot q j) ∈ roster i t ∧
      Crossing v i t (table x (Lineage.leafAddress hh a)) (rootKey) j := by
  obtain ⟨j,hj,row,_,use⟩ := last_loss log mem alloc inj sent on miss
  exact ⟨j,hj,row,use⟩

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
