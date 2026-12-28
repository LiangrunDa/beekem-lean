module

public import Proofs.BeeKEMVariants.D1.Stage.Run
public import Proofs.BeeKEMVariants.D1.Protocol.Home

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Home

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

def emitted : Command M → List (Request (Fin M))
  | .inl _ => []
  | .inr u => [u]

def requests (n : ℕ) := ((List.finRange Q).take n).flatMap fun b ↦ emitted (tr.cmd b)

def advance (homes : Fin M → Permit.Home (Fin M)) (b : Fin Q) :=
  let s := tr.idx b
  let d := s.plan (tr.cmd b)
  Permit.advance homes (feed s.state.hist homes d) d

def cache (n : ℕ) :=
  ((List.finRange Q).take n).foldl (advance tr) (fun _ ↦ Permit.blank (Fin M))

theorem segment (b : Fin Q) :
    (List.finRange Q).take (b.val+1) = (List.finRange Q).take b.val ++ [b] := by
  have h : b.val < (List.finRange Q).length := by simp
  simp [List.take_succ_eq_append_getElem h]

theorem requests_step (b : Fin Q) :
    requests tr (b.val+1) = requests tr b.val ++ emitted (tr.cmd b) := by
  simp only [requests, segment, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

theorem cache_step (b : Fin Q) :
    cache tr (b.val+1) = advance tr (cache tr b.val) b := by
  simp only [cache, segment, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem state_step (b : Fin Q) :
    (tr.base (b.val+1)).state = Ledger.run (tr.idx b).state (emitted (tr.cmd b)) := by
  rw [tr.ending,Trace.after]
  cases tr.cmd b <;> rfl

theorem ledger_eq (n : Nat) (bound : n ≤ Q) :
    Ledger.run (Ledger.init tr.anchor) (requests tr n) = (tr.base n).state := by
  induction n with
  | zero =>
    rw [Trace.base,tr.start]
    rfl
  | succ n ih =>
    let b : Fin Q := ⟨n,bound⟩
    have h : Ledger.run (Ledger.init tr.anchor) (requests tr b.val) = (tr.idx b).state := by
      rw [tr.old]
      exact ih b.isLt.le
    rw [show n+1 = b.val+1 from rfl, requests_step, state_step, ← h]
    exact List.foldl_append

theorem follows (n : ℕ) (bound : n ≤ Q) :
    Permit.Follows (Ledger.init tr.anchor) (fun _ ↦ Permit.blank (Fin M))
      (requests tr n) (cache tr n) := by
  induction n with
  | zero => exact .nil _ _
  | succ n ih =>
    let b : Fin Q := ⟨n,bound⟩
    have h := ih b.isLt.le
    rw [show n+1 = b.val+1 from rfl,requests_step,cache_step,advance]
    cases tr.cmd b with
    | inl _ =>
      rw [emitted,List.append_nil]
      exact h
    | inr u =>
      have f := snoc h (feed_ok _ (cache tr n) u)
      rw [ledger_eq tr n b.isLt.le,show n = b.val by rfl,← tr.old] at f
      exact f

theorem valid (n : ℕ) (bound : n ≤ Q) :
    Permit.Valid (tr.base n).state (cache tr n) := by
  rw [← ledger_eq tr n bound]
  exact (follows tr n bound).valid (Permit.started tr.anchor)

theorem atRound (b : Fin Q) : Permit.Valid (tr.idx b).state (cache tr b.val) := by
  rw [tr.old]
  exact valid tr b.val b.isLt.le

theorem source (n : ℕ) (bound : n ≤ Q) (known : i ∈ (tr.base n).state.hist.seen) :
    Permit.Source (Ledger.init tr.anchor) (fun _ ↦ Permit.blank (Fin M))
      (requests tr n) i (Permit.packet (tr.base n).state.hist i) := by
  rw [← ledger_eq tr n bound] at known ⊢
  exact (follows tr n bound).origin known

theorem after_request (cmd : tr.cmd q = .inr r) :
    (tr.base (q.val+1)).state = Ledger.step (tr.idx q).state r := by
  rw [state_step,cmd]
  rfl

theorem after_valid (cmd : tr.cmd q = .inr r) :
    Permit.Valid (Ledger.step (tr.idx q).state r) (cache tr (q.val+1)) := by
  rw [← after_request tr cmd]
  exact valid tr _ q.isLt

theorem any_supply (cmd : tr.cmd q = .inr r) {v : Option (Permit.Receipt (Fin M))}
    (ok : Permit.Supplied (tr.idx q).state.hist v ((tr.idx q).plan (tr.cmd q))) :
    cache tr (q.val+1) =
      Permit.advance (cache tr q.val) v ((tr.idx q).plan (tr.cmd q)) := by
  rw [cmd,Index.plan] at ok ⊢
  exact valid_unique (after_valid tr cmd) ((atRound tr q).step r ok)

theorem stopped {b : Bool} (stop : tr.cmd q = .inl b)
    (le : q.val ≤ n) (bound : n ≤ Q) :
    tr.client.move (tr.step n).value.app.localState = .inl b ∧
      requests tr n = requests tr q.val ∧ cache tr n = cache tr q.val ∧
      (tr.base n).state = (tr.base q.val).state := by
  induction le with
  | refl =>
    exact ⟨(congrArg tr.client.move (tr.same q).2.1.symm).trans stop,rfl,rfl,rfl⟩
  | @step m _ ih =>
    obtain ⟨mv,rs,cs,st⟩ := ih (Nat.le_of_succ_le bound)
    let p : Fin Q := ⟨m,bound⟩
    have h : tr.cmd p = .inl b := (congrArg tr.client.move (tr.same p).2.1).trans mv
    rw [show m.succ = p.val+1 from rfl,requests_step,cache_step,state_step]
    refine ⟨?_,?_,?_,?_⟩
    · rw [tr.last]
      dsimp only [settled,conclude]
      have u : command tr.client (tr.app p) = .inl b := h
      rw [u]
      exact h
    · rw [h,emitted,List.append_nil]
      exact rs
    · rw [advance,h]
      exact cs
    rw [h,tr.old]
    exact st

theorem length_before (cmd : tr.cmd q = .inr r) (le : n ≤ q.val) :
    (requests tr n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let p : Fin Q := ⟨m,by omega⟩
    rw [show m+1 = p.val+1 by rfl, requests_step, List.length_append,
      ih (Nat.le_of_succ_le le)]
    cases h : tr.cmd p with
    | inl b =>
      have stop := (stopped tr h (show p.val ≤ q.val from Nat.le_of_succ_le le) q.isLt.le).1
      have s : tr.cmd q = .inl b := (congrArg tr.client.move (tr.same q).2.1).trans stop
      rw [cmd] at s
      contradiction
    | inr _ => rfl

end Proofs.BeeKEM.Variants.C1.Home
