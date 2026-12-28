module

public import Proofs.BeeKEMVariants.D1.History.CorrectState

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Correct

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth Roster Recover

variable {Q M i j n z k : ℕ} {A α β γ : Type} {x u : Fin M} {q : Fin Q}
  {g h : Variants.C1.History (Fin M)} {s : View} {c : Stage.Index Q M}
  {a : Variants.C1.Event (Fin M)}

def absorb (g : Variants.C1.History (Fin M)) (x : Fin M) :
    List ℕ → Variants.C1.History (Fin M)
  | [] => g
  | j :: tail => absorb (g.receive x j) x tail

theorem delivery (q : Fin Q) {u : Stage.Command M} (hit : c.plan u = .receive x i) :
    Policy.ready c.state.hist.dag c.state.hist.event c.state.hist.seen
      c.state.hist.inbox i x = true ∧
    i ∈ c.state.hist.seen ∧ i ∉ c.state.hist.inbox x ∧
    (c.next q u).state.hist = absorb c.state.hist x [i] := by
  cases u with
  | inl _ => contradiction
  | inr _ =>
    obtain ⟨_,ok,seen,new,eq,_⟩ := Ledger.receive_origin hit
    exact ⟨ok,seen,new,eq⟩

theorem absorb_fields (g : Variants.C1.History (Fin M)) (x : Fin M) (xs : List ℕ) :
    (absorb g x xs).seen = g.seen ∧ (absorb g x xs).dag = g.dag ∧
      (absorb g x xs).event = g.event ∧ g.Extends (absorb g x xs) := by
  induction xs generalizing g with
  | nil => exact ⟨rfl,rfl,rfl,.refl _⟩
  | cons i xs ih =>
    obtain ⟨hs,hd,he,ext⟩ := ih (g.receive x i)
    exact ⟨hs,hd,he,(g.receive_extends x i).trans ext⟩

theorem absorb_inbox (g : Variants.C1.History (Fin M)) (x y : Fin M) (xs : List ℕ) (i : ℕ) :
    i ∈ (absorb g x xs).inbox y ↔ i ∈ g.inbox y ∨
      y = x ∧ ∃ j ∈ xs, j ∈ g.seen ∧ i ∈ g.dag.atEvent j := by
  induction xs generalizing g with
  | nil => simp [absorb]
  | cons j xs ih =>
    rw [absorb,ih,History.receive_seen,History.receive_dag]
    by_cases eq : y = x
    · subst y
      by_cases mem : j ∈ g.seen
      · simp [g.receive_inbox x j mem,mem,or_assoc]
      simp [g.receive_miss x j mem,mem]
    simp [g.receive_other x j eq,eq]

theorem absorb_congr (g : Variants.C1.History (Fin M)) (x : Fin M) {xs ys : List ℕ}
    (eq : xs.toFinset = ys.toFinset) : absorb g x xs = absorb g x ys := by
  obtain ⟨sx,dx,ex,_⟩ := absorb_fields g x xs
  obtain ⟨sy,dy,ey,_⟩ := absorb_fields g x ys
  refine History.eq_of_fields (sx.trans sy.symm) (dx.trans dy.symm) (ex.trans ey.symm) ?_
  funext y
  ext i
  simp only [absorb_inbox,← List.mem_toFinset,eq]

theorem absorb_closed {xs : List ℕ} (sub : xs.toFinset ⊆ g.seen)
    (closed : g.dag.Closed xs.toFinset) :
    (absorb g x xs).inbox x = g.inbox x ∪ xs.toFinset := by
  ext i
  rw [absorb_inbox,Finset.mem_union]
  simp only [true_and]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j,hj,_,hi⟩
    exact g.dag.event_subset closed (List.mem_toFinset.mpr hj) hi
  intro hi
  exact ⟨i,List.mem_toFinset.mp hi,sub hi,Finset.mem_insert_self ..⟩

theorem absorb_state {xs : List ℕ} (sub : xs.toFinset ⊆ g.seen)
    (closed : g.dag.Closed xs.toFinset) (old : g.inbox x ⊆ xs.toFinset) :
    materialize (absorb g x xs) ((absorb g x xs).inbox x) = receive g xs := by
  rw [absorb_closed sub closed,Finset.union_eq_right.mpr old]
  exact stable (absorb_fields g x xs).2.2.2 sub

structure Agreement (d : Stage.Public Q M α γ) : Prop where
  replay : ∀ (s : View) (xs : List ℕ), xs.toFinset = s →
    receive d.idx.state.hist xs = materialize d.idx.state.hist s
  localView : ∀ x (held : Stage.Held β) (s : View), s ⊆ d.idx.state.hist.inbox x →
    materialize (localHistory (snapshot_coherent d x held)) s = materialize d.idx.state.hist s
  arrivals : ∀ x (xs ys : List ℕ), xs.toFinset = ys.toFinset →
    absorb d.idx.state.hist x xs = absorb d.idx.state.hist x ys
  complete : ∀ x (xs : List ℕ), xs.toFinset ⊆ d.idx.state.hist.seen →
    d.idx.state.hist.dag.Closed xs.toFinset → d.idx.state.hist.inbox x ⊆ xs.toFinset →
    let h := absorb d.idx.state.hist x xs
    materialize h (h.inbox x) = receive d.idx.state.hist xs

theorem agreement (d : Stage.Public Q M α γ) : Agreement (β := β) d :=
  ⟨fun _ xs eq ↦ agree _ xs eq,fun x held _ ↦ local_state d x held,
    fun x _ _ ↦ absorb_congr _ x,fun _ _ ↦ absorb_state⟩

end BeeKEMVariants.Dynamic.D1Correct
end
