module

public import Proofs.BeeKEM.Security.LiveSeriesOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Rollover

variable {P : Suite} (I : Public.Inputs Bool P) (u : Bool) (g : Public.Group Bool P)

def message : Message Bool P :=
  .update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)

def turn : Public.Group Bool P := g.publish u (message I u g)

def rounds : Nat → Public.Group Bool P
  | 0 => g
  | m + 1 => turn I u (rounds m)

theorem rounds_cons (m : Nat) :
    rounds I u g (m + 1) = rounds I u (turn I u g) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rounds, ih, rounds]

theorem turn_rank : (turn I u g).rank = g.rank + 1 := nextId_insert _

theorem rank (m : Nat) : (rounds I u g m).rank = g.rank + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rounds, turn_rank, ih, Nat.add_assoc]

theorem seen (m : Nat) : g.seen ⊆ (rounds I u g m).seen := by
  induction m with
  | zero => exact Finset.Subset.refl _
  | succ m ih => exact ih.trans (Finset.subset_insert _ _)

theorem old (m : Nat) : Unchanged g.net (rounds I u g m).net g.seen := by
  induction m with
  | zero => exact ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ m ih =>
    have step := (rounds I u g m).unchanged u (message I u (rounds I u g m))
    exact ⟨ih.creator, ih.initial, fun i hi ↦ (step.past i (seen I u g m hi)).trans (ih.past i hi),
      fun i hi ↦ (step.msg i (seen I u g m hi)).trans (ih.msg i hi)⟩

theorem inbox (m : Nat) : (rounds I u g m).inbox u =
    g.inbox u ∪ Finset.Ico g.rank (g.rank + m) := by
  induction m with
  | zero => simp [rounds]
  | succ m ih =>
    change (rounds I u g m).advance u u = _
    rw [Public.Group.advance, ite_eq_left rfl, ih, rank, Nat.add_succ,
      Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right _ _), Finset.union_insert]

theorem peer (m : Nat) {x : Bool} (ne : x ≠ u) :
    (rounds I u g m).inbox x = g.inbox x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (rounds I u g m).advance u x = _
    rw [Public.Group.advance, ite_eq_right ne, ih]

theorem issued {j m : Nat} (hj : j < m) : g.rank + j ∈ (rounds I u g m).seen := by
  apply (rounds I u g m).sub u
  rw [inbox]
  exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)

theorem detail {j m : Nat} (hj : j < m) :
    let N := (rounds I u g m).net
    N.dag.past (g.rank + j) = g.inbox u ∪ Finset.Ico g.rank (g.rank + j) ∧
    N.msg (g.rank + j) = message I u (rounds I u g j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : j = m
    · subst j
      dsimp only
      rw [← rank I u g m]
      exact ⟨(parents_new _ _ _).trans ((inbox I u g m).trans (by rw [rank])),
        ite_eq_left rfl⟩
    · have lt : j < m := by omega
      have stable := (rounds I u g m).unchanged u (message I u (rounds I u g m))
      exact ⟨(stable.past _ (issued I u g lt)).trans (ih lt).1,
        (stable.msg _ (issued I u g lt)).trans (ih lt).2⟩

def middle (m : Nat) := rounds I false (Fork.merged I) m
def finish (m : Nat) := rounds I true (middle I m) m

theorem concurrent (m : Nat) : Concurrent (finish I m).net.dag 2 3 := by
  have stay (e : Nat) (he : e ∈ (Fork.staged I).seen) :
      (finish I m).net.dag.past e = Fork.graph.past e := by
    rw [← Fork.staged_graph I]
    exact ((old I true (middle I m) m).past _ (seen I false (Fork.merged I) m he)).trans
      ((old I false (Fork.merged I) m).past _ he)
  rw [Concurrent, stay _ (Fork.seenA I), stay _ (Fork.seenB I)]
  exact Fork.concurrent

variable {I g} {leaf : Bool → Nat → P.PK} (gen : Series.Generated I leaf)
include gen

theorem ready (h : Series.Ready I.initial leaf g) (m : Nat) :
    Series.Ready I.initial leaf (rounds I u g m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.publish u _ _ (gen u _ _)

theorem merged_ready : Series.Ready I.initial leaf (Fork.merged I) := by
  have a : Series.Ready I.initial leaf (Pair.updated I) :=
    (Series.joined I leaf).publish false _ _ (gen false 2 (Pair.tree I))
  have b : Series.Ready I.initial leaf (Fork.staged I) :=
    a.publish true _ _ (gen true 3 (Pair.tree I))
  exact (b.receive true 2 (Fork.seenA I)).receive false 3 (Fork.seenB I)

theorem finish_ready (m : Nat) : Series.Ready I.initial leaf (finish I m) :=
  ready true gen (ready false gen (merged_ready gen) m) m

end Proofs.BeeKEM.Security.Live.Rollover
