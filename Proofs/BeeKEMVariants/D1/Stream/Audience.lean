module

public import Proofs.BeeKEMVariants.D1.Stream.Invoice
public import Proofs.BeeKEMVariants.D1.Transport.FanCross

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def outside (n i : ℕ) :=
  Head.Fan.cross (Ledger.init tr.anchor) i (requests tr n)

theorem concurrent (le : n ≤ Q) {y : Fin M} (hit : y ∈ outside tr n i) :
    let h := (tr.base n).state.hist
    ∃ j ∈ h.seen, h.event j = .join y ∧
      j ∉ h.dag.atEvent i ∧ i ∉ h.dag.atEvent j := by
  have eq := Head.Fan.concurrent_join hit
  rw [requests_run tr n le] at eq
  exact eq

theorem audience (le : n ≤ Q) (earlier : q.val < n) (pub : tr.Posted q a) :
    let g := (tr.base n).state.hist
    let i := (tr.idx q).state.hist.rank
    i ∈ g.seen ∧ g.event i = a ∧ (Head.Fan.audience g i).card = (tr.frame q).n := by
  let h := (tr.idx q).state.hist
  have ext := (tr.later (n := q.val+1) earlier le).hist
  rw [tr.ending,Trace.after,(Stage.Index.send q pub).1] at ext
  have known : h.rank ∈ (h.publish a).seen := by rw [History.publish_seen]; exact Finset.mem_insert_self ..
  refine ⟨ext.seen known,(ext.event _ known).trans (History.publish_event ..),?_⟩
  rw [active_count tr pub]
  apply congrArg Finset.card
  ext y
  rw [Head.Fan.audience,Roster.mem_members,Roster.mem_members]
  exact ext.active_event known

theorem key_incident (le : n ≤ Q) (earlier : q.val < n) (pub : tr.Posted q a)
    {x : Fin M} (row : a.row = some x) (group : Word) (tags : Tags M) :
    let i := (tr.idx q).state.hist.rank
    incident tr n group tags i ≤
      ((tr.frame q).n - 1 + (outside tr n i).card)*ceiling tr n group tags := by
  let i := (tr.idx q).state.hist.rank
  obtain ⟨known,evt,num⟩ := audience tr le earlier pub
  have eq := requests_run tr n le
  have hi : i ∈ (Ledger.run (Ledger.init tr.anchor) (requests tr n)).hist.seen := by
    rw [eq]
    exact known
  have event : ((Ledger.run (Ledger.init tr.anchor) (requests tr n)).hist.event i).row = some x := by
    rw [eq,show (tr.base n).state.hist.event i = a from evt,row]
  have bound := Head.Fan.total_le (token M) (fee_le tr le group tags)
    tr.anchor (requests tr n) hi event
  dsimp only at bound
  rw [eq,show (Head.Fan.audience (tr.base n).state.hist i).card = (tr.frame q).n from num] at bound
  exact bound

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
