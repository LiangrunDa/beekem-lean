module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Wave

variable {U : Type} {P : Suite} {a b u x y : U} {xs us work : List U}
    {d r c k e j : Nat} {g : DAG} {s v : View} {qs : List (Query U)}

def records (r : Nat) (rows : List (Row U)) := rows.flatMap (fun b ↦ b.entries r)

def history (a b : U) (xs : List U) (r : Nat) (rows : List (Row U)) :=
  startLog a b xs ++ records r rows

def Private (h : Public.Group U P) (c : Nat) (qs : List (Query U)) : Prop :=
  ∀ x i, c < i → (i ∈ h.inbox x ↔ Query.update x i ∈ qs)

variable {h z : Public.Group U P} {C : U → Nat} {used : Finset (U × Nat)}
    {rows : List (Row U)}

theorem Private.initial (rank : h.rank = c + 1) : Private h c [] := by
  intro x i late
  have above : i ∉ h.inbox x := by
    intro hi
    have lt : i < h.rank := lt_nextId (h.sub x hi)
    omega
  simp [above]

variable [DecidableEq U]

theorem Private.step (conf : Private h c qs) (I : Public.Inputs U P) (C : U → Nat) (u : U)
    (r : Nat) : Private (rotate I h u (r+1)) c (qs ++ (row h C u r).entries r) := by
  intro x i late
  rw [List.mem_append,Row.rotations,← conf x i late]
  by_cases eq : x = u
  · subst x
    rw [rotate.inbox]
    simp [row]
  rw [rotate.other _ _ _ _ eq]
  simp [row,eq]

theorem tasksRun (I : Public.Inputs U P) (k r : Nat) (ok : Ready us c C h used)
    (conf : Private h c qs) (members : work ⊆ us) :
    ∃ z out rows, Run I k (some h,used) (tasks r C work) (some z,out) (records r rows) ∧
      rows.map Row.who = work ∧ (∀ b ∈ rows, b.Valid z.net.dag c r) ∧
      Private z c (qs ++ records r rows) ∧
      h.seen ⊆ z.seen ∧ Unchanged h.net z.net h.seen := by
  induction work generalizing h used C qs with
  | nil =>
    exact ⟨h,used,[],Run.nil _ _ _,rfl,by simp,by simpa [records],Finset.Subset.refl _,
      rfl,rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  | cons u work ih =>
    have mem : u ∈ us := members List.mem_cons_self
    let t := rotate I h u (r+1)
    let b := row h C u r
    obtain ⟨z,out,rows,done,names,good,privateEnd,more,steady⟩ :=
      ih (ok.step mem I r) (conf.step I C u r) (fun _ hy ↦ members (List.mem_cons_of_mem _ hy))
    have incl : h.seen ⊆ t.seen := rotate.seen I h u _
    have old := rotate.old I h u (r+1)
    have keep : b.Valid z.net.dag c r :=
      ⟨ok.room,ok.common u mem,fun j le ↦
        (steady.past _ (rotate.issued I h u (Nat.lt_succ_of_le le))).trans
          (rotate.past I h u (Nat.lt_succ_of_le le))⟩
    refine ⟨z,out,b :: rows,(runStep I k r ok mem).append done,?_,?_,?_,incl.trans more,?_⟩
    · exact congrArg (u :: ·) names
    · simpa only [List.forall_mem_cons] using And.intro keep good
    · rw [List.append_assoc] at privateEnd
      exact privateEnd
    exact ⟨steady.creator.trans old.creator,steady.initial.trans old.initial,
      fun e he ↦ (steady.past _ (incl he)).trans (old.past _ he),
      fun e he ↦ (steady.msg _ (incl he)).trans (old.msg _ he)⟩

theorem run (I : Public.Inputs U P) (k r : Nat) (good : (a :: b :: xs).Nodup)
    (members : work ⊆ a :: b :: xs) :
    ∃ h used rows, Run I k (none,∅) (requests a b xs r work) (some h,used)
        (history a b xs r rows) ∧ rows.map Row.who = work ∧
      (∀ t ∈ rows, t.Valid h.net.dag (base xs) r) ∧
      Private h (base xs) (records r rows) ∧ TwoHeights h := by
  obtain ⟨t,first,pre,ready,rank,heights⟩ := beginRun I k good
  obtain ⟨h,used,rows,done,names,valid,privateEnd,more,old⟩ :=
    tasksRun I k r ready (Private.initial rank) members
  refine ⟨h,used,rows,pre.append done,names,valid,privateEnd,more heights.one,more heights.three,
    ?_,?_⟩
  · rw [old.past _ heights.one,(old.restrict (t.closed _ heights.one)).materialize,heights.first]
  · rw [old.past _ heights.three,(old.restrict (t.closed _ heights.three)).materialize,heights.second]

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
