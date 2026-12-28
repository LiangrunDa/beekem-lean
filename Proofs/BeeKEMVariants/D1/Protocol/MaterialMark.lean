module

public import Proofs.BeeKEMVariants.D1.Protocol.MaterialReady

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Material

open Security Head.LocalName
open Head.Relay
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def marks (s : Ledger.State (Fin M)) (x : Fin M) := (D1Paid.received s x).image number

theorem size {s : Ledger.State (Fin M)} (ok : Ledger.Valid s) (x : Fin M) :
    (marks s x).card = (s.hist.inbox x).card := by
  rw [marks,Finset.card_image_of_injective _ injective,D1Paid.received]
  apply Finset.card_image_of_injOn
  intro j hj k hk
  exact address_injective ok (s.hist.sub x hj) (s.hist.sub x hk)

theorem grows {s u : Ledger.State (Fin M)} (ok : Ledger.Valid s)
    (le : Ledger.Progress s u) (x : Fin M) : marks s x ⊆ marks u x := by
  intro h hh
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image_of_mem _ (Finset.mem_image.mpr
    ⟨k,le.hist.inbox x hk,address_stable ok le (s.hist.sub x hk)⟩)

def gained (q : Fin Q) (x : Fin M) :=
  marks (tr.base (q.val+1)).state x \ marks (tr.idx q).state x

theorem number_new (q : Fin Q) (x : Fin M) :
    (gained tr q x).card = HotWire.committed tr q x := by
  have ok := (tr.certified q).valid
  have le := tr.log_inc q
  rw [gained,Finset.card_sdiff_of_subset (grows ok le x),
    size (tr.sound _ q.isLt).valid,size ok,HotWire.committed,
    Finset.card_sdiff_of_subset (le.hist.inbox x)]
def flip (s : View) (i : ℕ) := insert i s

theorem flip_all (s : View) (xs : List ℕ) : xs.foldl flip s = xs.toFinset ∪ s := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih,List.toFinset_cons,flip]
    ext a
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

def writes (q : Fin Q) (x : Fin M) := (gained tr q x).sort

theorem updated (q : Fin Q) (x : Fin M) :
    (writes tr q x).foldl flip (marks (tr.idx q).state x) =
      marks (tr.base (q.val+1)).state x ∧
    (writes tr q x).length = HotWire.committed tr q x ∧ (writes tr q x).Nodup := by
  rw [writes,flip_all,Finset.sort_toFinset,Finset.length_sort,number_new]
  exact ⟨Finset.sdiff_union_of_subset (grows (tr.certified q).valid (tr.log_inc q) x),
    rfl,Finset.sort_nodup ..⟩
theorem accepted (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    marks (tr.base (q.val+1)).state x =
      ((HotWire.fresh tr q.val x i).image (address (tr.idx q).state)).image number ∪
        marks (tr.idx q).state x := by
  obtain ⟨_,_,_,_,cmd,_⟩ := Home.receive_source tr hit
  rw [cmd,Stage.Index.plan] at hit
  have received := Ledger.receive_origin hit
  let s := (tr.idx q).state
  let nxt := (tr.base (q.val+1)).state
  have inbox : nxt.hist.inbox x = s.hist.inbox x ∪ s.hist.dag.atEvent i := by
    unfold nxt
    rw [Home.after_request tr cmd,received.2.2.2.2.2]
  have known := s.hist.dag.event_subset s.hist.closed received.2.2.1
  have same : (nxt.hist.inbox x).image (address nxt) =
      (nxt.hist.inbox x).image (address s) := by
    apply Finset.image_congr
    intro j hj
    rw [inbox] at hj
    exact address_stable (tr.certified q).valid (tr.log_inc q)
      (Finset.union_subset (s.hist.sub x) known hj)
  have split : nxt.hist.inbox x = (s.hist.dag.atEvent i \ s.hist.inbox x) ∪ s.hist.inbox x := by
    rw [inbox]
    ext j
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [marks,D1Paid.received,same,split,Finset.image_union,Finset.image_union,
    HotWire.fresh,← tr.old]
  rfl
def Puts (q : Fin Q) (x : Fin M) (keys : List ℕ) : Prop :=
  keys.foldl flip (marks (tr.idx q).state x) = marks (tr.base (q.val+1)).state x ∧
    keys.length = HotWire.committed tr q x

theorem put_one (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (src : Home.Origin tr q.val i b r e) (full : Home.Ordinary tr q x i) :
    Puts tr q x [number (Meta.causal tr b e).name] := by
  obtain ⟨_,_,_,_,_,_,out⟩ := Home.receive_source tr hit
  have m := Permit.Delta.single out full
  have pub : tr.Posted b e := Index.event_iff.mpr src.actual
  refine ⟨?_,(HotWire.ordinary_added tr hit full).symm⟩
  rw [flip_all,accepted tr hit,HotWire.fresh,← tr.old,← m.exact,
    ← Meta.causal_stable tr pub src.before q.isLt.le,← tr.old]
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,
    header,Meta.original,src.rank]
theorem put_delta {xs : List (Meta.Item M)} {db : Cache (Fin M)}
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (src : Home.Origin tr q.val i b r e) (sup : HotWire.Supply tr q.val b e xs db) :
    Puts tr q x ((HotWire.missing tr q.val b e x xs).map number) := by
  have pub : tr.Posted b e := Index.event_iff.mpr src.actual
  have ready := sup.ready
  have same := D1Paid.issued_packet tr pub src.before q.isLt.le
  rw [← same] at ready
  constructor
  · rw [flip_all,accepted tr hit,List.toFinset_map,HotWire.missing,← same,
      D1Paid.names_eq,D1Paid.missing_eq (D1Paid.material tr q.isLt.le) sup.path
        (D1Paid.issued_archive tr pub src.before q.isLt.le) ready,
      HotWire.fresh,src.rank,tr.old]
    rfl
  rw [List.length_map,HotWire.needed tr sup,HotWire.added tr hit,src.rank]

theorem put_none (deny : HotWire.Refused tr q) (x : Fin M) : Puts tr q x [] := by
  have nil : writes tr q x = [] := List.length_eq_zero_iff.mp
    ((updated tr q x).2.1.trans (HotWire.none_added tr deny x))
  have result := updated tr q x
  rw [nil] at result
  exact ⟨result.1,result.2.1⟩
end Proofs.BeeKEM.Variants.C1.Material
