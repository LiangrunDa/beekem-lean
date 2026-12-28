module

public import Proofs.BeeKEMVariants.D1.Paths.AccessRegister

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Ring
open D1Traverse.Address (Distinct)

variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {w : Wallet Q β} {s : Book (Option β)}

def Wallet.advance (w : Wallet Q β) (k : ℕ) : Option (Fin Q × β) → Wallet Q β
  | none => w
  | some (id,sk) => w.write k id sk

noncomputable section
variable (tr : Stage.Trace Q M α β γ A)

def own (e : ℕ → Fin Q) (x : Fin M) (q : Fin Q) : Option (Fin Q × β) :=
  if ((tr.idx q).event (tr.cmd q)).bind Event.row = some x then
    some (e (tr.idx q).state.hist.rank,(tr.lane (member M q)).1.pair.2)
  else none

def account (e : ℕ → Fin Q) (k : ℕ) (x : Fin M) : ℕ → Wallet Q β
  | 0 => Wallet.blank _ _
  | n+1 => if h : n < Q then (account e k x n).advance k (own tr e x ⟨n,h⟩)
    else account e k x n

theorem account_step (e : ℕ → Fin Q) (k : ℕ) (x : Fin M) (q : Fin Q) :
    account tr e k x (q.val+1) = (account tr e k x q.val).advance k (own tr e x q) := by
  rw [account,dite_eq_left q.isLt]

theorem distinct_before {q : Fin Q}
    (unique : Distinct e (tr.base (q.val+1)).state.hist.seen) :
    Distinct e (tr.base q.val).state.hist.seen := by
  have sub := (tr.log_inc q).hist.seen
  rw [← tr.old]
  exact fun j hj l hl ↦ unique _ (sub hj) _ (sub hl)

theorem steady (k : ℕ) (x : Fin M) (n : ℕ) (le : n ≤ Q)
    (unique : Distinct e (tr.base n).state.hist.seen) :
    Matches e (account tr e k x n) (stream tr k x n) := by
  induction n with
  | zero => exact initial e
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have prior := ih b.isLt.le (distinct_before tr (q := b) unique)
    rw [show n+1 = b.val+1 from rfl,account_step,stream_step,tick,own]
    by_cases mine : ((tr.idx b).event (tr.cmd b)).bind Event.row = some x
    · rw [ite_eq_left mine,ite_eq_left mine,Wallet.advance]
      apply prior.write (stream_ok tr k b.isLt.le x).valid
      intro j mark ne eq
      have seen := (tr.base b.val).state.hist.sub x
        (Finset.mem_filter.mp ((stream_support tr k b.isLt.le x j).mp mark)).1
      rw [← tr.old] at seen
      obtain ⟨a,pub,_⟩ := Option.bind_eq_some_iff.mp mine
      have here : (tr.idx b).state.hist.rank ∈ (tr.base (b.val+1)).state.hist.seen := by
        rw [tr.ending,Trace.after,(Stage.Index.send b pub).1]
        exact Finset.mem_insert_self ..
      exact ne (unique _ ((tr.log_inc b).hist.seen seen) _ here eq)
    rw [ite_eq_right mine,ite_eq_right mine,Wallet.advance]
    exact prior

theorem machine (k : ℕ) (x : Fin M) (n : ℕ) (le : n ≤ Q)
    (unique : Distinct e (tr.base n).state.hist.seen) :
    Matches e (account tr e k x n) ((D1Ring.machine tr k n).project x) := by
  rw [D1Ring.projected tr k le x]
  exact steady tr k x n le unique

theorem receive_unchanged (e : ℕ → Fin Q) (k : ℕ)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    account tr e k x (q.val+1) = account tr e k x q.val := by
  rw [account_step,own,Stage.Index.event,hit]
  rfl

end
end BeeKEMVariants.Dynamic.D1Access
