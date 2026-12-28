module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDepartRank
public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanAll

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

open Proximity Proximity.Departures Subview

variable {S : Finset (User m)}

local notation "view" => v.net.dag.atEvent (i.val+1)
local notation "tree" => v.net.materialize (view)
local notation "rootKey" => τ.key (Tree.depth (v.net.materialize (v.net.dag.past (i.val+1))))
local notation "netPath" => Security.Route (broadcasts v.net v.seen)
local notation "M" => Lineage.plan q hh v (i.val+1)

variable (log : Roster.Aligned v t.dag t.log) (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (sent : v.ops (i.val+1) = .update u τ)
include log mem alloc inj sent

variable (auth : Authored v.net v.ops v.seen) (pool : Within v.net (v.net.dag.atEvent (i.val+1)) S)
include auth pool

theorem depart_step (on : a ∈ chosen (M)) (miss : a ∉ roster i t) :
    ∃ l ∈ Subview.children i t, l.val+1 ∈ v.seen ∧ (∃ b σ, v.ops (l.val+1) = .update b σ) ∧
      rank v.net v.ops S (v.net.dag.atEvent (l.val+1)) < rank v.net v.ops S (view) ∧
      a ∈ (chosen (Lineage.plan q hh v (l.val+1))).erase (.inr l) := by
  obtain ⟨j,hj,row,loss,alarm,z,hz,via,_⟩ := last_loss log mem alloc inj sent on miss
  have sub := v.net.dag.event_subset v.closed mem
  have seen := sub hj
  obtain ⟨d,atD⟩ := List.mem_iff_getElem?.mp hz
  have src : IssuedAt v.net v.ops v.seen z.pk (.layer j d) := ⟨seen,z,atD,rfl⟩
  obtain ⟨b,σ,up,_⟩ := src.2.issuer v.honest src.1
  have updated : v.net.isUpdate j = true := by
    rw [Network.isUpdate,(v.honest j seen).2,up]
    rfl
  refine ⟨Repeated.slot q j,Subview.child_iff.mpr ⟨row,?_⟩,?_⟩
  · rwa [alloc.bound.number seen]
  rw [alloc.bound.number seen]
  exact ⟨seen,⟨b,σ,up⟩,rank_drop auth v.honest sub (v.net.dag.event_closed _) pool updated loss,
    mem_erase.mpr ⟨fun eq ↦ miss (eq ▸ row),into_row alloc inj seen hz via⟩⟩

theorem depart_collect (bound : rank v.net v.ops S (view) ≤ d) :
    (chosen (M)).erase (.inr i) ⊆ collect t d i := by
  induction d generalizing i u τ with
  | zero =>
    intro a ha
    obtain ⟨ne,on⟩ := mem_erase.mp ha
    by_cases now : a ∈ roster i t
    · exact mem_erase.mpr ⟨ne,now⟩
    obtain ⟨_,_,_,_,lt,_⟩ := depart_step log mem alloc inj sent auth pool on now
    exact (Nat.not_lt_zero _ (lt.trans_le bound)).elim
  | succ d ih =>
    intro a ha
    obtain ⟨ne,on⟩ := mem_erase.mp ha
    by_cases now : a ∈ roster i t
    · exact mem_union_left _ (mem_erase.mpr ⟨ne,now⟩)
    obtain ⟨l,edge,seen,⟨b,σ,up⟩,lt,there⟩ := depart_step log mem alloc inj sent auth pool on now
    have past := Subview.before edge
    rw [← log.graph] at past
    have sub := v.net.dag.event_subset (v.net.dag.event_closed (i.val+1))
      (mem_insert_of_mem past)
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,edge,ih seen up (pool.subset sub)
      (Nat.le_of_lt_succ (lt.trans_le bound)) there⟩)

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
