module

public import Proofs.BeeKEM.Security.SelectLevelsRecentRegular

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

variable {r : P.PK} {s : Security.Slot (User m)}

theorem edge_layer (edge : Edge (broadcasts v.net v.seen) p r) :
    ∃ c ∈ v.seen, ∃ u τ, v.ops c = .update u τ ∧
      ∃ j < (v.net.materialize (v.net.dag.past c)).depth, r = τ.key (j+1) ∧
        (p = τ.key j ∨ p ∈ layerPeers (v.net.materialize (v.net.dag.past c)) u τ j) := by
  obtain ⟨ver,known,used,rfl⟩ := edge
  obtain ⟨c,mem,hm⟩ := mem_broadcasts.mp known
  rw [(v.honest c mem).2] at hm
  cases sent : v.ops c with
  | update u τ =>
    rw [sent,Action.send,Message.versions] at hm
    obtain ⟨j,found⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    have perfect := (materialize_fits v.net (v.net.dag.past c)).perfect
    rw [List.length_reverse,Tree.plan_length perfect] at lt
    obtain rfl := Option.some.inj (found.symm.trans (plan_layer perfect v.keys u τ lt))
    refine ⟨_,mem,_,_,sent,_,lt,rfl,?_⟩
    simpa [Version.wrap,Version.recipients,Function.comp_def] using used
  | _ => simp [sent,Action.send,Message.versions] at hm

variable (alloc : Allocated hh x v) (inj : Function.Injective (table x))
include alloc inj

theorem edge_lift (edge : Edge (broadcasts v.net v.seen) p r)
    (dst : IssuedAt v.net v.ops v.seen r s) :
    ∃ a, IssuedAt v.net v.ops v.seen p a ∧ Dependency v.net v.ops v.seen a s := by
  obtain ⟨c,mem,u,τ,sent,j,lt,rfl,src⟩ := edge_layer edge
  have issued := issued_pathSlot v.honest mem sent lt
  rw [pathSlot,ite_eq_right (Nat.succ_ne_zero _)] at issued
  have eq := layer_unique alloc inj issued dst
  have target : s = pathSlot u c (v.net.materialize (v.net.dag.past c)).depth (j+1) := by
    rw [pathSlot,ite_eq_right (Nat.succ_ne_zero _),eq]
  rcases src with rfl|peer
  · exact ⟨_,issued_pathSlot v.honest mem sent lt.le,c,mem,u,τ,sent,j,lt,target,.inl rfl⟩
  obtain ⟨a,input⟩ := peer_input v.closed v.honest mem lt peer
  exact ⟨a,input.1.issued v.closed mem sent lt,c,mem,u,τ,sent,j,lt,target,.inr ⟨p,peer,input⟩⟩

theorem route_lift (path : Security.Route (broadcasts v.net v.seen) p r)
    (dst : IssuedAt v.net v.ops v.seen r s) :
    ∃ a, IssuedAt v.net v.ops v.seen p a ∧ Ancestor v.net v.ops v.seen a s := by
  induction path generalizing s with
  | refl => exact ⟨s,dst,.refl⟩
  | tail _ edge ih =>
    obtain ⟨a,issued,step⟩ := edge_lift alloc inj edge dst
    obtain ⟨b,src,prev⟩ := ih issued
    exact ⟨b,src,prev.tail step⟩

theorem leaf_path (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (leaf : (v.net.materialize (v.net.dag.atEvent c)).key b = some p) :
    ∃ a, IssuedAt v.net v.ops v.seen p a ∧ Ancestor v.net v.ops v.seen a (.layer c 0) := by
  obtain ⟨root,atRoot⟩ := head_layer mem v.honest sent
  have idx := materialize_indexed v.honest (v.net.dag.event_subset v.closed mem)
  obtain ⟨r,hit,path⟩ := idx.up leaf
  rw [Tree.resolve_of_root atRoot,List.mem_singleton] at hit
  subst r
  exact route_lift alloc inj path ⟨mem,root⟩
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
