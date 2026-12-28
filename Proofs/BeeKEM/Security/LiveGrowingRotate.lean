module

public import Proofs.BeeKEM.Security.LiveGrowingJoin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open Wave

variable {U : Type} {P : Suite} {r j : Nat}

def turns (u : U) (e : Nat) : Nat → List (Query U)
  | 0 => []
  | r+1 => .update u e :: turns u (e+1) r

theorem turns_mem (u : U) (e : Nat) (lt : j < r) :
    Query.update u (e+j) ∈ turns u e r := by
  induction r generalizing j e with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero => exact List.mem_cons_self
    | succ j =>
      rw [turns, show e + (j+1) = e+1+j by omega]
      exact List.mem_cons_of_mem _ (ih _ (by omega))

theorem turns_only (u : U) (e : Nat) (q : Query U) (mem : q ∈ turns u e r) :
    ∃ i, e ≤ i ∧ q = .update u i := by
  induction r generalizing e with
  | zero => contradiction
  | succ r ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨e, le_rfl, rfl⟩
    · obtain ⟨i, le, eq⟩ := ih _ mem
      exact ⟨i, Nat.le_of_succ_le le, eq⟩

def steps (u : U) (r : Nat) : List (Request U) := List.replicate r (.update u)

variable [DecidableEq U] (I : Public.Inputs U P) (g : Public.Group U P) (u : U)

def rotate : Nat → Public.Group U P
  | 0 => g
  | r+1 => Round.post I (rotate r) u

namespace rotate

theorem cons (r : Nat) :
    rotate I g u (r+1) = rotate I (Round.post I g u) u r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rotate, ih, rotate]

theorem rank (r : Nat) : (rotate I g u r).rank = g.rank + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [rotate, show (Round.post I (rotate I g u r) u).rank = (rotate I g u r).rank + 1
      from nextId_insert _, ih, Nat.add_assoc]

theorem seen (r : Nat) : g.seen ⊆ (rotate I g u r).seen := by
  induction r with
  | zero => exact Finset.Subset.refl _
  | succ r ih => exact ih.trans (Finset.subset_insert _ _)

theorem old (r : Nat) : Unchanged g.net (rotate I g u r).net g.seen := by
  induction r with
  | zero => exact ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ r ih =>
    have later := (rotate I g u r).unchanged u (Round.message I (rotate I g u r) u)
    exact ⟨ih.creator, ih.initial,
      fun i mem ↦ (later.past i (seen I g u r mem)).trans (ih.past i mem),
      fun i mem ↦ (later.msg i (seen I g u r mem)).trans (ih.msg i mem)⟩

theorem earlier (r : Nat) {i : Nat} (mem : i ∈ g.seen) :
    let d := rotate I g u r
    d.net.materialize (d.net.dag.past i) = g.net.materialize (g.net.dag.past i) := by
  have stable := old I g u r
  dsimp only
  rw [stable.past i mem, (stable.restrict (g.closed i mem)).materialize]

theorem inbox (r : Nat) :
    (rotate I g u r).inbox u = g.inbox u ∪ Finset.Ico g.rank (g.rank+r) := by
  induction r with
  | zero => simp [rotate]
  | succ r ih =>
    change (rotate I g u r).advance u u = _
    rw [Public.Group.advance, ite_eq_left rfl, ih, rank, Nat.add_succ,
      Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right _ _), Finset.union_insert]

theorem other (r : Nat) {x : U} (ne : x ≠ u) : (rotate I g u r).inbox x = g.inbox x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (rotate I g u r).advance u x = _
    rw [Public.Group.advance, ite_eq_right ne, ih]

theorem issued (lt : j < r) : g.rank+j ∈ (rotate I g u r).seen := by
  apply (rotate I g u r).sub u
  rw [inbox]
  exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)

theorem past (lt : j < r) :
    (rotate I g u r).net.dag.past (g.rank+j) = g.inbox u ∪ Finset.Ico g.rank (g.rank+j) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases eq : j = r
    · subst j
      rw [← rank I g u r]
      exact (parents_new _ _ _).trans ((inbox I g u r).trans (by rw [rank]))
    · have before : j < r := by omega
      have stable := (rotate I g u r).unchanged u (Round.message I (rotate I g u r) u)
      exact (stable.past _ (issued I g u before)).trans (ih before)

variable {v : View} {xs : List U} {g u}

theorem fixed (h : Fixed v xs g) (mem : u ∈ xs) (r : Nat) : Fixed v xs (rotate I g u r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.post I mem

theorem run (k : Nat) (used : Finset (U × Nat)) (h : Fixed v xs g) (mem : u ∈ xs) (r : Nat) :
    Run I k (some g, used) (steps u r) (some (rotate I g u r), used) (turns u g.rank r) := by
  induction r generalizing g with
  | zero => exact Run.nil _ _ _
  | succ r ih =>
    have tail := ih (h.post I mem)
    have next : (Round.post I g u).rank = g.rank+1 := nextId_insert _
    rw [next] at tail
    rw [steps, List.replicate_succ, turns, cons]
    exact (update I k used (h.member mem)).append tail

end rotate

end Proofs.BeeKEM.Security.Live.Growing
