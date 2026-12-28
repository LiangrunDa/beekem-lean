module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedStep

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

variable {as : List (Item M)} {φ : Slots M} {w : Network M} {msg : Input M}

theorem top_end (src : Boundary.Topo g.dag (gap g x i) is) (out : i ∉ g.inbox x) :
    ∃ ys, is = ys ++ [i] := by
  have root : i ∈ is := by
    apply List.mem_toFinset.mp
    rw [src.listed]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self ..),out⟩
  obtain ⟨ys,more,rfl⟩ := List.append_of_mem root
  have nil : more = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    have mem : j ∈ gap g x i := by
      rw [← src.listed]
      exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    have hit := Finset.mem_sdiff.mp mem
    have ne := (List.nodup_cons.mp (List.nodup_append.mp src.nodup).2.1).1
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp src.order).2.1).1
    rcases Finset.mem_insert.mp ((Finset.mem_union.mp hit.1).resolve_left hit.2) with rfl | past
    · exact ne hj
    exact later _ hj past
  exact ⟨ys,by rw [nil]⟩

theorem Supply.events (src : Supply g x i f as) (out : i ∉ g.inbox x) :
    ∃ is, Permit.Delta g x i is ∧ as.map Item.event = is.map g.event ∧
      as.getLast? = some (CatchUp.moveItem f (incoming g i)) := by
  obtain ⟨is,top,rfl⟩ := src
  refine ⟨is,⟨top.nodup,?_⟩,?_,?_⟩
  · rw [top.listed]
    ext j
    simp only [gap,Finset.mem_sdiff,Finset.mem_union]
    tauto
  · rw [packets,List.map_map,List.map_map]
    rfl
  obtain ⟨ys,rfl⟩ := top_end top out
  simp [packets]

def receipt (after : Network M) : Input M → Option (Permit.Receipt (Fin M))
  | .deliver x as =>
    as.getLast?.map fun a ↦
      ⟨a.event,(D1Pool.read (after x).store.pool x).isSome,as.map Item.event⟩
  | _ => none

theorem receipt_ok (ok : Correct w g φ) (known : i ∈ g.seen) (fresh : i ∉ g.inbox x)
    (src : Supply g x i (φ x) as) :
    let msg := Input.deliver x as
    Permit.Supplied g (receipt (step w msg) msg) (.receive x i) := by
  obtain ⟨is,delta,eq,last⟩ := src.events fresh
  have result := ((ok x).accept known fresh src).1
  refine ⟨is,delta,?_⟩
  dsimp only [receipt,step]
  rw [Function.update_self,last,eq,result.ready.pool.same]
  change some (⟨g.event i,(Permit.seat (g.receive x i) ((g.receive x i).inbox x) x).isSome,
      is.map g.event⟩ : Permit.Receipt (Fin M)) = _
  rw [Permit.seat_active,History.receive_inbox g x i known]
  rfl

theorem permit_source {st : Ledger.State (Fin M)} {r : Request (Fin M)}
    (ok : Correct w st.hist φ) (src : Supplied st.hist φ msg (Ledger.plan st r)) :
    Permit.Supplied st.hist (receipt (step w msg) msg) (Ledger.plan st r) := by
  cases dec : Ledger.plan st r with
  | receive x i =>
    rw [dec,Supplied] at src
    obtain ⟨as,rfl,data⟩ := src
    obtain ⟨_,_,known,fresh,_⟩ := Ledger.receive_origin dec
    exact receipt_ok ok known fresh data
  | _ => trivial

end BeeKEMVariants.Dynamic.Maintained
