module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWirePlan

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def missing (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (xs : List (D1Wire.Meta.Item M)) :=
  D1Paid.names (D1Paid.received (tr.base n).state x) xs
    (.real (D1Wire.Meta.causal tr b e))

def fresh (n : ℕ) (x : Fin M) (i : ℕ) :=
  let g := (tr.base n).state.hist
  g.dag.atEvent i \ g.inbox x

def ids (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (xs : List (D1Wire.Meta.Item M)) :=
  (missing tr n b e x xs).map (D1Paid.resolve (tr.base n).state)

structure Supply (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (xs : List (D1Wire.Meta.Item M))
    (db : Cache (Fin M)) : Prop where
  path : Path (D1Wire.Meta.pool tr n) (fun _ ↦ none) xs db
  ready : Ready db (.real (Sig := Unit) (D1Wire.Meta.causal tr b e))
  names : visible xs = ((tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank).sort.map
    (address (tr.base n).state)
  order : ∀ x, Boundary.Topo (tr.base n).state.hist.dag
    (fresh tr n x (tr.idx b).state.hist.rank) (ids tr n b e x xs)

theorem supply (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q) :
    ∃ xs db, Supply tr n b e xs db := by
  obtain ⟨xs,db,path,names,ready⟩ := D1Paid.issued_schedule tr pub prior bound
    (Boundary.Topo.sorted _ _)
  refine ⟨xs,db,path,ready,names,?_⟩
  intro x
  rw [ids,missing,← D1Paid.issued_packet tr pub prior bound]
  rw [← D1Paid.issued_packet tr pub prior bound] at ready
  exact D1Paid.delta_order (D1Paid.material tr bound) path
    (D1Paid.issued_archive tr pub prior bound) ready (Boundary.Topo.sorted _ _) names x

variable {xs : List (D1Wire.Meta.Item M)} {db : Cache (Fin M)}

theorem needed (sup : Supply tr n b e xs db) (x : Fin M) :
    (missing tr n b e x xs).length = (fresh tr n x (tr.idx b).state.hist.rank).card := by
  have order := sup.order x
  rw [← order.listed, List.toFinset_card_of_nodup order.nodup,ids,List.length_map]

theorem loaded (sup : Supply tr n b e xs db) :
    (visible xs).length = ((tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank).card := by
  rw [sup.names,List.length_map,Finset.length_sort]

theorem source_at (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q)
    (sup : Supply tr n b e xs db) {key : Name (Fin M)}
    (mem : key ∈ missing tr n b e x xs) :
    key ∈ visible (xs ++ [.real (D1Wire.Meta.causal tr b e)]) ∧
    ∃ c : Fin Q, c.val < n ∧ ∃ a, tr.Posted c a ∧ (Stamp.fields tr c a).name = key ∧
      (Stamp.fields tr c a).packet.event =
        (tr.base n).state.hist.event (D1Paid.resolve (tr.base n).state key) := by
  constructor
  · exact (List.mem_filter.mp (List.mem_dedup.mp mem)).1
  have haveKey := List.mem_toFinset.mpr mem
  have ready := sup.ready
  have same := D1Paid.issued_packet tr pub prior bound
  rw [← same] at ready
  have sent := D1Paid.issued_archive tr pub prior bound
  have auth := D1Paid.material tr bound
  rw [missing,← same,D1Paid.names_eq,D1Paid.missing_eq auth sup.path sent ready] at haveKey
  obtain ⟨j,freshJ,rfl⟩ := Finset.mem_image.mp haveKey
  have known := (tr.base n).state.hist.dag.event_subset (tr.base n).state.hist.closed
    (auth.origins _ sent).known (Finset.mem_sdiff.mp freshJ).1
  obtain ⟨c,u,a,src⟩ := Home.origin tr n bound known
  have name := ((address_iff auth.valid).mp src.index).2
  refine ⟨c,src.before,a,Index.event_iff.mpr src.actual,name.symm,?_⟩
  rw [D1Paid.resolve_eq auth.valid known,Stamp.packet,src.packet]
  rfl

end Proofs.BeeKEM.Variants.C1.HotWire
