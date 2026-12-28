module

public import Proofs.BeeKEM.Security.SelectLevelsRecentRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {x : Draw P m q h} {hh : 0 < h} {b u : User m} {τ : Tape P}
    {c j l : Nat} {i : Slot q} {p : P.PK}

variable {a : Coord m q} {F : Profile m q}

def chosen (F : Profile m q) := univ.filter fun a ↦ value F.leaves a = true

theorem mem_chosen : a ∈ chosen F ↔ value F.leaves a = true :=
  ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem mark_leaf (hh : 0 < h) :
    F.mark (Lineage.leafAddress hh a) = true ↔ a ∈ chosen F := by
  rw [mem_chosen]
  cases a <;> rfl

theorem chosen_card (on : 0 < F.keep i) :
    (chosen F).card = (active i F).card+1 := by
  have eq : chosen F = insert (.inr i) (active i F) := by
    ext a
    rw [mem_insert,mem_active,mem_chosen]
    by_cases same : a = .inr i
    · subst a
      exact iff_of_true (decide_eq_true on) (.inl rfl)
    rw [or_iff_right same,and_iff_right same]
  rw [eq,card_insert_of_notMem (fun h ↦ (mem_active.mp h).1 rfl)]

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "M" => Lineage.plan q hh v (i.val+1)

variable (alloc : Allocated hh x v)
include log mem alloc

theorem member_key (leaf : (tree).key b = some p) :
    table x (Lineage.leafAddress hh (address i t b)) = p := by
  obtain ⟨j,issued,key,eq⟩ := member_address log mem leaf
  rw [eq,address_personal]
  exact (alloc.leaf b j p issued key).symm

variable (sent : v.ops (i.val+1) = .update u τ) (inj : Function.Injective (table x))
include sent inj

theorem roster_subset : roster i t ⊆ chosen (M) := by
  intro a live
  obtain ⟨b,hb,rfl⟩ := mem_image.mp live
  obtain ⟨p,leaf⟩ := (member_iff log mem).mp hb
  obtain ⟨s,src,path⟩ := leaf_path alloc inj mem sent leaf
  obtain ⟨dst,place,key⟩ := alloc.lookup src
  have eq := inj (key.trans (member_key log mem alloc leaf).symm)
  exact (mark_leaf hh).mp (Lineage.marks ⟨s,path,eq ▸ place⟩)

theorem subset_of_current (now : ∀ b, Ancestor.Current v.net v.ops v.seen (i.val+1) b) :
    chosen (M) ⊆ roster i t := by
  intro a on
  obtain ⟨s,path,addr⟩ := Lineage.leaf_reserved alloc mem sent (mem_chosen.mp on)
  obtain ⟨p,issued,_⟩ := path.to_root v.closed v.honest mem sent
  cases s with
  | person b idx =>
    have leaf := now b idx p path issued.2
    refine mem_image.mpr ⟨b,(member_iff log mem).mpr ⟨p,leaf⟩,Lineage.leaf_injective (hh := hh)
      (inj ?_)⟩
    have eq : personal q hh b (Archive.entry v.net idx) = Lineage.leafAddress hh a :=
      Option.some.inj addr
    rw [member_key log mem alloc leaf,← eq]
    exact alloc.leaf _ _ _ issued.1 issued.2
  | spare =>
    rw [place] at addr
    split at addr <;> cases a <;> simp [Lineage.leafAddress,spare,init,focus] at addr
  | layer =>
    obtain ⟨_,_,_,lt,_⟩ := issued.2.issuer v.honest issued.1
    have zero := Lineage.altitude_of_place addr
    have lo : Lineage.altitude (Lineage.leafAddress hh a) = 0 := by cases a <;> rfl
    rw [lo,Security.Slot.height] at zero
    omega
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
