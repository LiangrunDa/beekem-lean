module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireTrace
public import Proofs.BeeKEMVariants.D1.Transport.RelayArchive

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def ask (b : Fin Q) (e : Event (Fin M)) :=
  (HotWire.station tr b e).top.wire.filterMap Head.Fan.aux

def selected (b : Fin Q) (e : Event (Fin M)) :=
  Depot.needed (HotWire.station tr b e).files (ask tr b e)

def response (n : ℕ) (b : Fin Q) (e : Event (Fin M)) :=
  (selected tr b e).map (note (address (tr.base n).state))

def slots (n : ℕ) (y : Fin M) :=
  Depot.index (address (tr.base n).state) (Meta.papers tr n y)

theorem obtained (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) :
    Depot.get (slots tr n e.author) (HotWire.refs tr b e) =
      (some (response tr n b e),(response tr n b e).length) := by
  have now : Head.Fan.Aligned (HotWire.station tr b e) := Head.Fan.history _ _ _ _
  have archive : Head.Fan.Line (Meta.papers tr n e.author) :=
    (Head.Fan.history (Meta.token M) e.author tr.anchor (Meta.requests tr n)).papers
  rw [HotWire.refs,← Meta.causal_stable tr pub prior bound,response,List.length_map]
  exact Depot.get_eq now.papers now.wire (slot := slots tr n e.author)
    (f := address (tr.base n).state) (fun p hp ↦ Depot.covers archive _ p
      (Meta.retain tr prior.le bound e.author (Depot.subset _ _ hp)))

theorem current (le : b.val ≤ n) (bound : n ≤ Q) (e : Event (Fin M)) :
    ∀ p ∈ response tr n b e, Meta.pool tr n (.aux p) := by
  intro p hp
  obtain ⟨k,old,rfl⟩ := List.mem_map.mp hp
  exact .aux (Meta.retain tr le bound e.author (Depot.subset _ _ old))

def names (ps : List (Note (Fin M) Unit)) :=
  ps.flatMap fun p ↦ p.body.filterMap Sum.getLeft?

theorem names_part (f : ℕ → Name (Fin M)) (ps : Head.Archive (Fin M) Unit) :
    names (ps.map (note f)) = (ps.flatMap (fun p ↦ p.body.filterMap Head.Fan.real)).map f := by
  have only (rs : List Head.Link) :
      (links f rs).filterMap Sum.getLeft? = (rs.filterMap Head.Fan.real).map f := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases r with
      | real i => exact congrArg (List.cons (f i)) ih
      | note k => exact ih
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,names,List.flatMap_cons,List.flatMap_cons,List.map_append]
    exact congrArg₂ List.append (only p.body) ih
theorem receipt (prior : b.val ≤ n) (bound : n ≤ Q) (mem : Sum.inr j ∈ HotWire.refs tr b e) :
    (names (response tr n b e)).toFinset =
      HotWire.entries (HotWire.through (HotWire.archive tr n e.author) j) := by
  have hit : j ∈ (HotWire.refs tr b e).filterMap Sum.getRight? :=
    List.mem_filterMap.mpr ⟨_,mem,rfl⟩
  rw [HotWire.refs,Meta.prior_links,(HotWire.links_eq _ _).2] at hit
  have seen : ask tr b e ≠ [] := List.ne_nil_of_mem hit
  rw [HotWire.through_eq tr prior bound mem,HotWire.notes,HotWire.entries_eq,
    response,names_part,selected,Depot.needed,ite_eq_right seen,Depot.part_real,
    List.toFinset_map,direct_eq]

theorem absent (no : (HotWire.refs tr b e).filterMap Sum.getRight? = []) (n : ℕ) :
    response tr n b e = [] := by
  rw [HotWire.refs,Meta.prior_links,(HotWire.links_eq _ _).2] at no
  have zero : ask tr b e = [] := no
  rw [response,selected,Depot.needed,ite_eq_left zero,List.map_nil]
end Proofs.BeeKEM.Variants.C1.Material
