module

public import Proofs.BeeKEM.Security.SelectLevelsBiasAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

variable {L : Type} [DecidableEq L]

def Short (q : Nat) (msg : Message (User m) P) : Prop :=
  (rows msg).length ≤ q+3 ∧ ∀ ps ∈ rows msg, ps.length ≤ q+2

theorem short_send {t : Tree (User m) P} (fit : Fits t (q+1))
    (K : Keys P) (a : Action (User m) P) : Short q (a.send K t) := by
  cases a with
  | add | remove => simp [Short,rows,Action.send,Message.versions]
  | update u τ =>
    have high : t.depth ≤ Nat.clog 2 (q+3) := by
      rw [fit.height]
      exact Nat.clog_mono_right 2 (Nat.succ_le_succ fit.used)
    unfold Short
    simp only [rows,Action.send,Message.versions,List.length_map,List.length_reverse,
      Tree.plan_length fit.perfect]
    refine ⟨high.trans (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le),?_⟩
    intro ps mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp hv
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    rw [List.length_reverse,Tree.plan_length fit.perfect] at lt
    rw [plan_layer fit.perfect K u τ lt] at get
    obtain rfl := Option.some.inj get
    simp only [Version.wrap,List.length_map]
    exact (layerPeers_length fit.perfect u τ lt).2.trans (Nat.le_of_lt_succ
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_pred_of_lt (lt.trans_le high))).trans_lt
        (Nat.pow_pred_clog_lt_self 2 (show 1 < q+3 by omega))))

theorem fits_before (N : Network (User m) P) (i : Slot q) :
    Fits (N.materialize (N.dag.past (i.val+1))) (q+1) :=
  (materialize_fits N _).mono ((Finset.card_filter_le _ _).trans
    (Lottery.Audit.ancestors N.dag i))

variable (z : Tags L m q h) (g : DAG) (qs : List (Query (User m)))

theorem short_replay (n : Nat) (le : n ≤ q+1) (op : Nat) : Short q (HeaderLog.replay z g qs n op) := by
  induction n with
  | zero => simp [Short,HeaderLog.replay,rows,Message.versions]
  | succ n ih =>
    by_cases same : op = n+1
    · subst op
      rw [HeaderLog.now]
      exact short_send (fits_before (HeaderLog.network z g qs (HeaderLog.replay z g qs n)) ⟨n,le⟩) _ _
    simp only [HeaderLog.replay,ite_eq_right same]
    exact ih (Nat.le_of_succ_le le)

theorem short_peers (op : Nat) :
    (peerRows z g qs op).length ≤ q+3 ∧ ∀ ps ∈ peerRows z g qs op, ps.length ≤ q+2 :=
  short_replay z g qs _ le_rfl op

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
