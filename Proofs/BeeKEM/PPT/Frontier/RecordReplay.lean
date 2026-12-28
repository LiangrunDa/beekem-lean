module

public import Proofs.BeeKEM.PPT.Frontier.RecordFounder
public import Proofs.BeeKEM.PPT.Frontier.RecordSend
public import Proofs.BeeKEM.PPT.Frontier.RecordBound

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def step (M Q h : Nat) (dg log msgs : Word) (n : Nat) : Word :=
  let c := owner dg log
  let tr := treeBuild c (unaryWord c) msgs dg (get dg (n+1))
  let new := send M Q h (n+1) log tr
  (writeTab (Q+2) msgs (n+1) new).take (budget M Q h)

def initial (Q : Nat) : Word := repeatTab (Q+2) (removeMsg 0 (encList encBits []))

def replay (M Q h : Nat) (dg log : Word) : Word :=
  (List.range (Q+1)).foldl (step M Q h dg log) (initial Q)

theorem step_eq {g : DAG} (hg : DagBound Q g) (qs : List (Query (User M)))
    (n : Nat) (hn : n ≤ Q) (room : Nat.clog 2 (Q+2) < h) :
    step M Q h (dagCode Q g) (logCode qs) (messages M Q h g qs n) n =
      messages M Q h g qs (n+1) := by
  let N := network h g qs Q n
  have small : ∀ j ∈ g.past (n+1), j < Q+2 :=
    fun _ h ↦ (g.ranked h).trans_le (by omega)
  have tr : treeBuild (HeaderLog.founder g qs).val (unaryWord (HeaderLog.founder g qs).val)
      (messages M Q h g qs n) (dagCode Q g) (viewCode (g.past (n+1))) =
      treeCode (wire M Q h) 0 (N.materialize (g.past (n+1))) := by
    have ok := treeBuild_value (wire M Q h) 0 (Q := Q) N (g.past (n+1)) (g.past_closed _) small
    change treeBuild _ ((wire M Q h).pk 0 (symbol (Wide.init (HeaderLog.founder g qs)))) _ _ _ = _
      at ok
    rw [symbol_value, init_id] at ok
    exact ok
  dsimp only [step]
  rw [owner_value hg, get_dagCode hg, tr, send_eq]
  refine Eq.trans (congrArg (List.take (budget M Q h)) ?_)
    (List.take_of_length_le (messages_length g qs (n+1) (by omega) room))
  unfold writeTab
  conv => rhs; unfold messages msgArray
  unfold tab
  apply congrArg (encList encBits)
  refine List.map_congr_left fun j hj ↦ ?_
  dsimp only
  have lt : j < Q+2 := List.mem_range.mp hj
  rw [messages, get_msgArray _ _ _ _ lt]
  by_cases eq : j = n+1
  · rw [ite_eq_left eq]
    subst j
    dsimp only [network, HeaderLog.network]
    rw [HeaderLog.now]
  · rw [ite_eq_right eq]
    simp only [network, HeaderLog.network, HeaderLog.replay, ite_eq_right eq]

theorem replay_eq {g : DAG} (hg : DagBound Q g) (qs : List (Query (User M)))
    (room : Nat.clog 2 (Q+2) < h) :
    replay M Q h (dagCode Q g) (logCode qs) = messages M Q h g qs (Q+1) := by
  suffices ∀ n, n ≤ Q+1 →
      (List.range n).foldl (step M Q h (dagCode Q g) (logCode qs)) (initial Q) =
        messages M Q h g qs n from this (Q+1) le_rfl
  intro n le
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
    exact step_eq hg qs n (by omega) room

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
