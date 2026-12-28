module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireMerge

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def committed (q : Fin Q) (x : Fin M) :=
  ((tr.base (q.val+1)).state.hist.inbox x \ (tr.idx q).state.hist.inbox x).card

theorem none_added (deny : Refused tr q) (x : Fin M) :
    committed tr q x = 0 := by simp [committed,deny.2.2]

theorem added (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    committed tr q x = (fresh tr q.val x i).card := by
  obtain ⟨_,_,_,_,cmd,_⟩ := Home.receive_source tr hit
  rw [cmd,Index.plan] at hit
  rw [committed,Home.after_request tr cmd,(Ledger.receive_origin hit).2.2.2.2.2,
    fresh,← tr.old]
  apply congrArg Finset.card
  ext k
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem ordinary_added (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) : committed tr q x = 1 := by
  obtain ⟨_,_,_,_,_,_,out⟩ := Home.receive_source tr hit
  have delta := Permit.Delta.single out full
  rw [added tr hit,fresh,← tr.old,← delta.exact]
  simp

theorem ordinary_committed (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i) (full : Home.Ordinary tr q x i) :
    committed tr q x = if gate tr q x i then 1 else 0 := by
  have actual := decision tr cmd idx
  split
  · rename_i yes
    rw [ite_eq_left yes] at actual
    exact ordinary_added tr actual full
  rename_i no
  rw [ite_eq_right no] at actual
  exact none_added tr (refused tr actual) x

theorem merged_committed {xs : List (D1Wire.Meta.Item M)}
    (result : Catchup tr q b e x i xs) :
    committed tr q x =
      if trial tr q b e x i xs then (records tr q b e x xs).length else 0 := by
  split
  · rename_i yes
    have hit := result.verdict
    rw [ite_eq_left yes] at hit
    exact (added tr hit).trans result.length.symm
  rename_i no
  exact none_added tr (result.keep (Bool.eq_false_iff.mpr no)) x

theorem sent_committed (pub : tr.Posted b e) : committed tr b e.author = 1 := by
  have eq : (tr.base (b.val+1)).state.hist = (tr.idx b).state.hist.publish e :=
    D1Wire.Meta.history_eq tr pub
  have out : (tr.idx b).state.hist.rank ∉ (tr.idx b).state.hist.inbox e.author :=
    fun h ↦ (tr.idx b).state.hist.fresh ((tr.idx b).state.hist.sub _ h)
  rw [committed,eq,History.publish_inbox]
  have single : insert (tr.idx b).state.hist.rank ((tr.idx b).state.hist.inbox e.author) \
      (tr.idx b).state.hist.inbox e.author = {(tr.idx b).state.hist.rank} := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_sdiff,Finset.mem_singleton]
    exact ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h,h.symm ▸ out⟩⟩
  rw [single,Finset.card_singleton]

end Proofs.BeeKEM.Variants.C1.HotWire
