module

public import Proofs.BeeKEM.Security.PhaseRenewIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Diary

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n k q : Nat}

variable [DecidableEq U]

abbrev Response (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Reply U P)

abbrev Machine (U Ω : Type) [DecidableEq U] (P : Suite) :=
  Controller.State U (State U Ω P) × Nat

def book (s : State U Ω P) : Book U := s.group.elim (empty U) table

def number : Reply U P → Nat
  | .published _ z => z.id
  | .delivered i => i
  | _ => 0

def snapshot : Reply U P → View
  | .snapshot z => z.seen
  | _ => ∅

def advance (B : Book U) : Response U P n → Book U
  | .inl z => append B z
  | .inr _ => B

def observe (B : Book U) (r : Request U) (y : Response U P n) : Query U :=
  let op := match r with
    | .challenge a c => (B.index a c).getD 0
    | _ => y.elim number (fun _ ↦ 0)
  let seen := y.elim snapshot (fun _ ↦ ∅)
  r.record (Answer.mk () () op seen false)

variable (D : Data U Ω P n) (k : Nat) (s : State U Ω P) (r : Request U)

theorem book_index : (book s).index = s.index := by
  cases s with
  | mk x g => cases g <;> rfl

theorem book_dag : (book s).dag = (D.sample s).net.dag := by
  cases s with
  | mk x g => cases g <;> rfl

theorem publish_step (x : Ω) (g : Group U P) (a : Action U P) (src : D.supplied x g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    let ans := (D.issue r x g a src made).answer
    append (table g) ans.reply = book ans.state ∧ number ans.reply = ans.op := by
  unfold Data.issue
  split
  · exact ⟨table_publish _ _ _,rfl⟩
  exact ⟨rfl,rfl⟩

theorem ordinary :
    let ans := (D.transition k s r).answer
    append (book s) ans.reply = book ans.state ∧ number ans.reply = ans.op := by
  obtain ⟨x,_ | g⟩ := s
  · cases r with
    | create u xs =>
      cases xs with
      | nil => exact ⟨(table_create ..).symm,rfl⟩
      | cons => exact ⟨rfl,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  cases r with
  | create _ xs => cases xs <;> exact ⟨rfl,rfl⟩
  | add | remove | update =>
    rw [Data.transition]
    exact publish_step ..
  | deliver =>
    rw [Data.transition]
    unfold Data.deliver
    split
    · exact ⟨rfl,rfl⟩
    split <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem record (r : Request U) (ordinaryOnly : ∀ u c, r ≠ .challenge u c) :
    let ans := (D.transition k s r).answer
    observe (n := n) (book s) r (.inl ans.reply) = r.record ans := by
  have same := (ordinary D k s r).2
  cases r with
  | challenge => exact (ordinaryOnly _ _ rfl).elim
  | compromise => cases s; rfl
  | reveal | deliver => rfl
  | _ => simp only [observe,Sum.elim_inl,Request.record,same]

theorem step (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (st : Machine U Ω P) (b : Bool) :
    let v := if r.cost = 0 then none else some b
    let ans := (D.derived f).game.call k ω st r v
    advance (book st.1.1) ans.reply = book ans.state.1.1 ∧
      observe (book st.1.1) r ans.reply = r.record ans := by
  cases r with
  | challenge u c =>
    cases b <;> refine ⟨rfl,?_⟩ <;>
      simp only [observe,Request.record,book_index] <;> rfl
  | reveal => exact ⟨rfl,rfl⟩
  | create u xs => exact ⟨(ordinary D k st.1.1 (.create u xs)).1,
      record D k st.1.1 (.create u xs) (by intro _ _ h; contradiction)⟩
  | add a b => exact ⟨(ordinary D k st.1.1 (.add a b)).1,
      record D k st.1.1 (.add a b) (by intro _ _ h; contradiction)⟩
  | remove a b => exact ⟨(ordinary D k st.1.1 (.remove a b)).1,
      record D k st.1.1 (.remove a b) (by intro _ _ h; contradiction)⟩
  | update u => exact ⟨(ordinary D k st.1.1 (.update u)).1,
      record D k st.1.1 (.update u) (by intro _ _ h; contradiction)⟩
  | compromise u => exact ⟨(ordinary D k st.1.1 (.compromise u)).1,
      record D k st.1.1 (.compromise u) (by intro _ _ h; contradiction)⟩
  | deliver a c x => exact ⟨(ordinary D k st.1.1 (.deliver a c x)).1,
      record D k st.1.1 (.deliver a c x) (by intro _ _ h; contradiction)⟩

end Diary
end Proofs.BeeKEM.Security.Live.Phase
