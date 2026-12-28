module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

open Head.Relay

theorem landed (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    i ∈ (tr.base (q.val+1)).state.hist.inbox x := by
  obtain ⟨_,_,_,_,cmd,_⟩ := Home.receive_source tr hit
  rw [cmd,Stage.Index.plan] at hit
  rw [Home.after_request tr cmd,(Ledger.receive_origin hit).2.2.2.2.2]
  exact Finset.mem_union_right _ (Finset.mem_insert_self ..)

theorem covered (pub : tr.Posted b e) (lt : b.val < n) (last : n ≤ Q)
    (past : (tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank ⊆
      (tr.base n).state.hist.inbox x) :
    (Material.names (Material.response tr n b e)).toFinset ⊆
      D1Paid.received (tr.base n).state x := by
  have scanned := (HotWire.named_scan tr pub lt last x).mpr past
  by_cases no : (HotWire.refs tr b e).filterMap Sum.getRight? = []
  · rw [Material.absent tr no]
    exact Finset.empty_subset _
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ no
  obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp hj
  cases r with
  | inl _ => contradiction
  | inr k =>
    rw [Material.receipt tr lt.le last mem,HotWire.through_eq tr lt.le last mem]
    have clear : decide ((HotWire.remaining tr n b e x).card = 0) = true :=
      (List.all_eq_true.mp scanned) _ mem
    exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (of_decide_eq_true clear))

theorem paid_reply (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (src : Home.Origin tr q.val i b r e) :
    (Material.names (Material.response tr q.val b e)).toFinset ⊆
      D1Paid.received (tr.base (q.val+1)).state x := by
  have pub : tr.Posted b e := Stage.Index.event_iff.mpr src.actual
  have stable : Material.response tr (q.val+1) b e = Material.response tr q.val b e :=
    congrArg Prod.snd (Material.stable tr e src.before.le (Nat.le_succ _) q.isLt)
  rw [← stable]
  apply covered tr pub (src.before.trans (Nat.lt_succ_self _)) q.isLt
  rw [← src.rank]
  exact (tr.base (q.val+1)).state.hist.localClosed x i (landed tr hit)

def keep (q : Fin Q) (x : Fin M) : Option (Material.Report M) :=
  match (tr.idx q).plan (tr.cmd q) with
  | .receive y _ => if y = x then Material.request tr q x else none
  | _ => none

def bought (n : ℕ) (x : Fin M) :=
  ((List.finRange Q).take n).filterMap (fun q ↦ keep tr q x)

theorem carry (q : Fin Q) (x : Fin M) :
    bought tr (q.val+1) x = bought tr q.val x ++ (keep tr q x).toList := by
  rw [bought,Home.segment,List.filterMap_append,bought]
  simp [List.filterMap_cons,Option.toList]
  cases keep tr q x <;> rfl

theorem accepted (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    ∃ b r e, Home.Origin tr q.val i b r e ∧
    keep tr q x = some (Material.report tr q.val b e) := by
  obtain ⟨b,u,e,src,cmd,_⟩ := Home.receive_source tr hit
  have idx := src.index
  rw [← tr.old] at idx
  refine ⟨b,u,e,src,?_⟩
  rw [keep,hit]
  exact (ite_eq_left rfl).trans (Material.hit tr cmd idx src)

end Proofs.BeeKEM.Variants.C1.ChainMaterial
