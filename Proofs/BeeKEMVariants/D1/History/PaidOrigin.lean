module

public import Proofs.BeeKEMVariants.D1.History.PaidRevisit

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
open D1Wire.Meta

variable {q : Fin Q} {a : Variants.C1.Event (Fin M)} {db : Cache (Fin M)}
    {xs : List (Packet (Fin M) Unit)} {homes : Fin M → Permit.Home (Fin M)}
    (tr : Stage.Trace Q M α β γ A)

def Direct (x : Fin M) (i : ℕ) (q : Fin Q) : Prop :=
  (tr.idx q).plan (tr.cmd q) = .receive x i ∨
    ∃ a, (tr.idx q).plan (tr.cmd q) = .publish a ∧ x = a.author ∧ i = (tr.idx q).state.hist.rank

def NewAt (x : Fin M) (i : ℕ) (q : Fin Q) : Prop :=
  i ∈ (tr.base (q.val+1)).state.hist.inbox x \ (tr.idx q).state.hist.inbox x

theorem inbox_step (q : Fin Q) :
    (tr.base (q.val+1)).state.hist =
      Ledger.nextHist (tr.idx q).state ((tr.idx q).plan (tr.cmd q)) := by
  rw [tr.ending,Stage.Trace.after]
  cases tr.cmd q <;> rfl

theorem direct_new (direct : Direct tr x i q) : NewAt tr x i q := by
  rw [NewAt,inbox_step]
  rcases direct with receive | ⟨a,sent,rfl,rfl⟩
  · rw [receive,Ledger.nextHist]
    cases cmd : tr.cmd q with
    | inl _ => rw [cmd] at receive; contradiction
    | inr r =>
      rw [cmd] at receive
      obtain ⟨_,_,known,miss,_⟩ := Ledger.receive_origin (r := r) (s := (tr.idx q).state) receive
      exact Finset.mem_sdiff.mpr ⟨(tr.idx q).state.hist.receive_mem x i known,miss⟩
  rw [sent,Ledger.nextHist,History.publish_inbox]
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,
    fun old ↦ (tr.idx q).state.hist.fresh ((tr.idx q).state.hist.sub _ old)⟩

theorem new_direct (new : NewAt tr x i q) (later : q.val < n) (last : n ≤ Q)
    (active : Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
      ((tr.base n).state.hist.dag.atEvent i) x) :
    Direct tr x i q := by
  have h := new
  rw [NewAt,inbox_step,Finset.mem_sdiff] at h
  obtain ⟨here,old⟩ := h
  cases step : (tr.idx q).plan (tr.cmd q) with
  | publish a =>
    rw [step,Ledger.nextHist] at here
    by_cases same : x = a.author
    · refine .inr ⟨a,step,same,?_⟩
      rw [same,History.publish_inbox] at here
      rw [same] at old
      exact (Finset.mem_insert.mp here).resolve_right old
    rw [History.publish_other _ _ same] at here
    exact (old here).elim
  | receive y j =>
    rw [step,Ledger.nextHist] at here
    by_cases same : x = y
    · subst y
      have eq : i = j := by
        by_contra ne
        exact no_skip_trace tr step new ne later last active
      exact .inl (eq ▸ step)
    rw [History.receive_other _ _ _ same] at here
    exact (old here).elim
  | _ => rw [step] at here; exact (old here).elim

theorem introduced (last : n ≤ Q) (got : i ∈ (tr.base n).state.hist.inbox x) :
    ∃ q : Fin Q, q.val < n ∧ NewAt tr x i q := by
  induction n with
  | zero => rw [Stage.Trace.base,tr.start] at got; contradiction
  | succ n ih =>
    by_cases earlier : i ∈ (tr.base n).state.hist.inbox x
    · obtain ⟨q,lt,first⟩ := ih (by omega) earlier
      exact ⟨q,Nat.lt_succ_of_lt lt,first⟩
    let q : Fin Q := ⟨n,last⟩
    refine ⟨q,Nat.lt_succ_self n,Finset.mem_sdiff.mpr ⟨got,?_⟩⟩
    rw [tr.old]
    exact earlier

theorem new_unique {r : Fin Q} (left : NewAt tr x i q) (right : NewAt tr x i r) : q = r := by
  have no {q r : Fin Q} (hq : NewAt tr x i q) (hr : NewAt tr x i r)
      (lt : q.val < r.val) : False := by
    have earlier := (tr.later (show q.val + 1 ≤ r.val from lt) r.isLt.le).hist
    have outside := (Finset.mem_sdiff.mp hr).2
    rw [tr.old] at outside
    exact outside (earlier.inbox x (Finset.mem_sdiff.mp hq).1)
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (no right left))
    (Nat.le_of_not_gt (no left right)))

theorem direct_iff (last : n ≤ Q)
    (active : Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
      ((tr.base n).state.hist.dag.atEvent i) x) :
    i ∈ (tr.base n).state.hist.inbox x ↔ ∃! q : Fin Q, q.val < n ∧ Direct tr x i q := by
  constructor
  · intro got
    obtain ⟨q,lt,new⟩ := introduced tr last got
    refine ⟨q,⟨lt,new_direct tr new lt last active⟩,?_⟩
    exact fun r h ↦ new_unique tr (direct_new tr h.2) new
  rintro ⟨q,⟨lt,direct⟩,_⟩
  exact (tr.later (show q.val+1 ≤ n from lt) last).hist.inbox _
    (Finset.mem_sdiff.mp (direct_new tr direct)).1

theorem paid_direct_iff (last : n ≤ Q) (i : ℕ) (x : Fin M) :
    let g := (tr.base n).state.hist
    Policy.paid g.dag g.event (g.inbox x) x i = true ↔
      ∀ j ∈ g.dag.past i, Active g.dag g.event (g.dag.atEvent j) x →
        ∃! q : Fin Q, q.val < n ∧ Direct tr x j q := by
  dsimp only
  rw [Policy.paid,decide_eq_true_eq]
  simp only [Policy.active_iff]
  exact forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun act ↦ direct_iff tr last act

theorem ledger_direct (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    let g := (tr.idx q).state.hist
    ∀ j ∈ g.dag.past i, Active g.dag g.event (g.dag.atEvent j) x →
      ∃! r : Fin Q, r.val < q.val ∧ Direct tr x j r := by
  dsimp only
  rw [tr.old]
  apply (paid_direct_iff tr q.isLt.le i x).mp
  rw [← tr.old]
  cases cmd : tr.cmd q with
  | inl _ => rw [cmd] at hit; contradiction
  | inr r =>
    rw [cmd] at hit
    exact ready_paid (Ledger.receive_origin (r := r) (s := (tr.idx q).state) hit).2.1

end BeeKEMVariants.Dynamic.D1Paid
end
