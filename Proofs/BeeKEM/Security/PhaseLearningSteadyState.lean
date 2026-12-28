module

public import Proofs.BeeKEM.Security.PhaseLearningLeast
public import Proofs.BeeKEM.Security.CommonPackTake
public import Proofs.BeeKEM.Security.PhaseJournal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open IdealSecret Wide.Select.Common.Pack

namespace Journey

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (w : Nat → Bool) (y : Nat → Bits n)

def finish (s : Public.State U P) (j : Nat) : Play U P n → Transcript U
  | .stop b => ⟨Public.graph s,[],b,false⟩
  | .ask r next =>
    let a := I.plain k s r
    let rep := Public.responseAt out y w j r a
    (finish a.state (j+r.cost) (next rep)).record r a

theorem script (s : Public.State U P) (j : Nat) (a : Play U P n)
    (save : Transcript U → Transcript U) :
    ((I.script k s j save a).fill out).eval (Controller.schedule w y) =
      save (finish I k out w y s j a) := by
  induction a generalizing j s save with
  | stop => rfl
  | ask r next ih =>
    rw [Public.Inputs.script,finish]
    dsimp only
    rw [Public.reading_eval]
    exact ih _ _ _ _

theorem derived (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (A : Player U P n) :
    Public.visible ((D.derived f).game.run A k w (x,y)) =
      finish (D.publicInputs x) k (fun p ↦ f x p.op (D.rootOutput x p)) w y
        (none,∅) 0 (A (.inl (.ready (D.initial x)))) := by
  rw [D.derived_tree,Public.Inputs.tree,script]
  rfl

def seen (s : Public.State U P) := s.1.elim ∅ Public.Group.seen

def Keeps (s t : Public.State U P) :=
  ∀ i ∈ seen s, i ∈ seen t ∧ (Public.graph t).past i = (Public.graph s).past i

omit [DecidableEq U] in
theorem self (s : Public.State U P) : Keeps s s := fun _ h ↦ ⟨h,rfl⟩

theorem issue (g : Public.Group U P) (u : U) (p : Message U P) (used : Finset (U × Nat)) :
    Keeps (some g,used) ((g.issue u p).state,used) ∧
      (g.issue u p).op ∈ seen ((g.issue u p).state,used) :=
  ⟨fun i hi ↦ ⟨Finset.mem_insert_of_mem hi,(g.unchanged u p).past i hi⟩,
    Finset.mem_insert_self ..⟩

theorem preserves (s : Public.State U P) (r : Request U) :
    let a := I.plain k s r
    Keeps s a.state ∧ (0 < issued (r.record a) → issued (r.record a) ∈ seen a.state) := by
  obtain ⟨g,used⟩ := s
  cases r with
  | create u xs =>
    cases g <;> cases xs <;> exact ⟨fun _ h ↦ ⟨h,rfl⟩,fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
  | add | update | remove =>
    cases g with
    | none => exact ⟨self _,fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record,issued]
      split
      · exact ⟨(issue _ _ _ _).1,fun _ ↦ (issue _ _ _ _).2⟩
      · exact ⟨self _,fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
  | deliver u c x =>
    refine ⟨?_,fun h ↦ (Nat.lt_irrefl 0 h).elim⟩
    cases g with
    | none => exact self _
    | some g =>
      change Keeps (some g,used) ((g.deliver u c x).state,used)
      rw [Public.Group.deliver]
      split
      · exact self _
      split
      · split <;> exact fun _ h ↦ ⟨h,rfl⟩
      · exact self _
  | _ => exact ⟨fun _ h ↦ ⟨h,rfl⟩,fun h ↦ (Nat.lt_irrefl 0 h).elim⟩

theorem retained (s : Public.State U P) (j : Nat) (a : Play U P n) :
    ∀ i ∈ seen s, (finish I k out w y s j a).dag.past i = (Public.graph s).past i := by
  induction a generalizing s j with
  | stop => exact fun _ _ ↦ rfl
  | ask r next ih =>
    intro i hi
    rw [finish]
    obtain ⟨later,same⟩ := (preserves I k s r).1 i hi
    exact (ih _ _ _ i later).trans same

omit [DecidableEq U] in
theorem pos (s : Public.State U P) : 0 < Public.boundary s.1 := by
  cases s.1 <;> exact Nat.succ_pos _

theorem before (s : Public.State U P) (u : U) (c : Nat) :
    (Public.fetch s u c).op < Public.boundary s.1 := by
  obtain ⟨g,used⟩ := s
  cases g with
  | none => exact Nat.zero_lt_one
  | some g =>
    change (g.index u c).getD 0 < g.rank
    cases eq : g.index u c with
    | none => exact Nat.succ_pos _
    | some i =>
      rw [Public.Group.index] at eq
      split at eq
      · have hit := List.mem_of_getElem? eq
        rw [Public.Group.sent,List.mem_reverse,Finset.mem_sort] at hit
        exact lt_nextId (Finset.mem_filter.mp hit).1
      contradiction

end Journey

end Proofs.BeeKEM.Security.Live.Phase.Learning
