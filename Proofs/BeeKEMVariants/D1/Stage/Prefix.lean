module

public import Proofs.BeeKEMVariants.D1.Stage.Dispatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

namespace Index
open Replay
variable {c : Index Q M} {u : Command M} {f : Fin Q → Bool} {k : ℕ}

structure Sound (c : Index Q M) (f : Fin Q → Bool) (k : ℕ) : Prop where
  valid : Ledger.Valid c.state
  cat : Catalog c.state.hist c.book
  rank : c.state.hist.rank = (issued f k).length+1
  agree : ∀ b : Fin Q, b.val < k → f b = c.sent b

theorem initial (x : Fin M) (f : Fin Q → Bool) : (start Q x).Sound f 0 := by
  refine ⟨Ledger.valid_init x,?_,?_,fun b lt ↦ False.elim (Nat.not_lt_zero _ lt)⟩
  · intro j mem
    exact False.elim (Finset.notMem_empty _ mem)
  simp [start,Ledger.init,Birth.issued]

theorem event_iff : c.event u = some a ↔ c.plan u = .publish a := by
  cases h : c.plan u <;> simp [event,h]

theorem history (c : Index Q M) (q : Fin Q) (u : Command M) :
    (c.next q u).state.hist = Ledger.nextHist c.state (c.plan u) := by
  cases u <;> rfl

theorem progress (c : Index Q M) (q : Fin Q) (u : Command M) :
    Ledger.Progress c.state (c.next q u).state := by
  cases u with
  | inl _ => exact .refl _
  | inr _ => exact Ledger.step_progress _ _

theorem send (q : Fin Q) (pub : c.event u = some a) :
    (c.next q u).state.hist = c.state.hist.publish a ∧
      (c.next q u).book = Function.update c.book c.state.hist.rank (c.work q u) := by
  constructor
  · rw [history,event_iff.mp pub]
    rfl
  simp [next,pub]

theorem pass (q : Fin Q) (off : c.event u = none) :
    (c.next q u).state.hist.seen = c.state.hist.seen ∧ (c.next q u).book = c.book ∧
      (c.next q u).state.hist.rank = c.state.hist.rank := by
  have book : (c.next q u).book = c.book := by simp [next,off]
  rw [history]
  unfold event at off
  cases h : c.plan u <;> simp [h,Ledger.nextHist,book] at off ⊢

theorem Sound.next (h : c.Sound f q.val) (flag : f q = (c.event u).isSome) :
    (c.next q u).Sound f (q.val + 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · cases u with
    | inl _ => exact h.valid
    | inr _ => exact Ledger.valid_step h.valid _
  · cases ev : c.event u with
    | some a =>
      obtain ⟨_,_,_,p⟩ := origin ev
      obtain ⟨he,be⟩ := send q ev
      rw [he,be,work,ev]
      exact h.cat.send p q
    | none =>
      obtain ⟨se,be,_⟩ := pass q ev
      rw [be]
      intro j hj
      rw [se] at hj
      exact h.cat.retain (progress c q u).hist hj
  · rw [issued_step,flag]
    cases ev : c.event u with
    | some a =>
      rw [(send q ev).1]
      simp [h.rank]
    | none => simp [(pass q ev).2.2,h.rank]
  intro b lt
  change f b = Function.update c.sent q (c.event u).isSome b
  by_cases eq : b = q
  · rw [eq,Function.update_self,flag]
  rw [Function.update_of_ne eq]
  exact h.agree b (lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e ↦ eq (Fin.ext e)))

theorem Sound.born (h : c.Sound f q.val) (flag : f q = (c.event u).isSome)
    (pub : c.event u = some a) : lookup f c.state.hist.rank = some q :=
  lookup_iff.mpr ⟨flag.trans (by rw [pub]; rfl),h.rank⟩

theorem Sound.current (h : c.Sound f q.val) (flag : f q = (c.event u).isSome) :
    ∀ b ≤ q, f b = c.amend q u b := by
  intro b le
  exact (h.next flag).agree _ (Nat.lt_succ_of_le (Fin.le_def.mp le))

theorem Sound.old (h : c.Sound f k) {j : ℕ} (mem : j ∈ c.state.hist.seen) :
    ∃ b : Fin Q, b.val < k ∧ lookup f j = some b ∧ lookup c.sent j = some b := by
  have bound := c.state.hist.before mem
  rw [h.rank] at bound
  obtain ⟨b,lt,ok⟩ := lookup_old (c.state.hist.positive j mem) (Nat.le_of_lt_succ bound)
  exact ⟨b,lt,ok,lookup_agree ok (fun a ha ↦ h.agree a ((Fin.le_def.mp ha).trans_lt lt))⟩

section
variable {α : Type} {T : Tree (Q*(M+1)) α} {d : Env (Q*(M+1)) α} {z : Fin Q}

theorem Sound.plan_for (h : c.Sound f q.val) (flag : f q = (c.event u).isSome)
    (ar : Saved T d f z (member M q) c.state.hist c.book) (pub : c.event u = some a) :
    Prepared T d f z q (c.work q u) := by
  obtain ⟨_,_,_,p⟩ := origin pub
  rw [work,pub]
  exact publish_plan h.cat p ar (h.born flag pub)

theorem Sound.address_parent (h : c.Sound f q.val) (flag : f q = (c.event u).isSome)
    (p : Prepared T d f z q (c.work q u)) (pub : c.event u = some a)
    {i : ℕ} (hi : i ∈ parents (c.work q u).n) (dirty : i ∈ (c.work q u).dirty) (side' : Bool) :
    c.target q u (M-i) side' = some (ref (((c.work q u).addresses f z) (side i side'))) := by
  rw [target_parent hi p.size dirty, p.read_parent (work_ok h.cat pub q)
    (h.born flag pub) (h.current flag) hi]

theorem Sound.address_root (h : c.Sound f q.val) (flag : f q = (c.event u).isSome)
    (p : Prepared T d f z q (c.work q u)) (pub : c.event u = some a) (onRow : c.live u) :
    c.target q u M false = some (ref (((c.work q u).addresses f z) 1)) := by
  have pos := work_pos h.cat pub q
  rw [target_root q onRow,p.equal_ref (work_ok h.cat pub q) (h.born flag pub)
    (h.current flag) (by decide) (by omega)]

end

end Index

end BeeKEMVariants.Dynamic.Stage
