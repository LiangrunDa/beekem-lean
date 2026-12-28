module

public import Proofs.BeeKEM.Security.Target
public import Proofs.BeeKEM.Wallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U : Type} {P : Suite} {s v : View} {i j : Nat}

def nextId (s : View) : Nat := s.sup id + 1

@[simp] theorem nextId_empty : nextId ∅ = 1 := rfl

theorem lt_nextId (hi : i ∈ s) : i < nextId s :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

@[simp] theorem nextId_fresh (s : View) : nextId s ∉ s :=
  fun h ↦ (lt_irrefl _) (lt_nextId h)

@[simp] theorem nextId_insert (s : View) : nextId (insert (nextId s) s) = nextId s + 1 := by
  rw [nextId, Finset.sup_insert, id_eq, sup_eq_left.mpr]
  exact Nat.le_succ _

def parents (g : DAG) (s v : View) (i : Nat) : View :=
  if i = nextId s then v else if i ∈ s then g.past i else ∅

theorem parents_old (g : DAG) (v : View) (hi : i ∈ s) :
    parents g s v i = g.past i := by
  simp [parents, hi, (lt_nextId hi).ne]

@[simp] theorem parents_new (g : DAG) (s v : View) : parents g s v (nextId s) = v :=
  ite_eq_left rfl

def grow (g : DAG) (s v : View) (closed : g.Closed s) (sub : v ⊆ s)
    (ready : g.Closed v) : DAG where
  past := parents g s v
  ranked := by
    intro i j h
    unfold parents at h
    split at h
    · subst j
      exact lt_nextId (sub h)
    · split at h
      · exact g.ranked h
      · contradiction
  trans := by
    intro i j h
    by_cases new : j = nextId s
    · subst j
      rw [parents_new] at h ⊢
      rw [parents_old _ _ (sub h)]
      exact ready i h
    by_cases old : j ∈ s
    · rw [parents_old _ _ old] at h ⊢
      rw [parents_old _ _ (closed j old h)]
      exact g.trans h
    simp [parents, new, old] at h

structure Unchanged (old new : Network U P) (s : View) : Prop where
  creator : new.creator = old.creator
  initial : new.initial = old.initial
  past : ∀ i ∈ s, new.dag.past i = old.dag.past i
  msg : ∀ i ∈ s, new.msg i = old.msg i

namespace Unchanged

variable {x y : Network U P} (h : Unchanged x y s)
include h

theorem restrict (sub : v ⊆ s) : Unchanged x y v :=
  ⟨h.creator, h.initial, fun _ hi ↦ h.past _ (sub hi), fun _ hi ↦ h.msg _ (sub hi)⟩

theorem closed (hc : x.dag.Closed v) (sub : v ⊆ s) : y.dag.Closed v := by
  intro i hi
  rw [h.past i (sub hi)]
  exact hc i hi

theorem cuts : y.dag.cuts s = x.dag.cuts s := by
  apply Finset.filter_congr
  intro k _
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦ forall_congr' fun j ↦
    forall_congr' fun hj ↦ by rw [h.past j hj]

theorem cut : y.dag.cut s = x.dag.cut s := by
  unfold DAG.cut
  split
  · have aux (a b : View) (eq : a = b) (ha : a.Nonempty) (hb : b.Nonempty) :
        a.max' ha = b.max' hb := by subst b; rfl
    exact aux _ _ h.cuts _ _
  · rfl

theorem prior : y.dag.prior s = x.dag.prior s := by rw [DAG.prior, DAG.prior, h.cut]

theorem batch : y.dag.batch s = x.dag.batch s := by rw [DAG.batch, DAG.batch, h.cut]

theorem payload : y.payload s = x.payload s := by
  rw [Network.payload, Network.payload, h.batch]
  exact List.map_congr_left fun i hi ↦ h.msg i (x.dag.batch_sub s ((Finset.mem_sort _).mp hi))

theorem materialize [DecidableEq U] : y.materialize s = x.materialize s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have small := x.dag.prior_lt hs
      have prev := ih _ small (h.restrict small.1)
      have ev : y.dag.atEvent (s.max' hs) = x.dag.atEvent (s.max' hs) := by
        rw [DAG.atEvent, DAG.atEvent, h.past _ (s.max'_mem hs)]
      conv_lhs => rw [Network.materialize, dite_eq_left hs]
      conv_rhs => rw [Network.materialize, dite_eq_left hs]
      dsimp only
      rw [h.prior, prev, ev, h.msg _ (s.max'_mem hs), h.payload]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at h ⊢
      rw [Network.start, Network.start, h.creator, h.initial]

end Unchanged

variable [DecidableEq U]

structure Extends (old new : Sample U P) : Prop where
  retained : Controller.Retains old new
  keys : ∀ i ∈ old.seen, new.keys = old.keys
  op : ∀ i ∈ old.seen, new.ops i = old.ops i
  past : ∀ i ∈ old.seen, new.net.dag.past i = old.net.dag.past i
  tree : ∀ i ∈ old.seen, new.net.materialize (new.net.dag.past i) =
    old.net.materialize (old.net.dag.past i)

namespace Extends

variable {x y z : Sample U P}

theorem refl (x : Sample U P) : Extends x x :=
  ⟨.refl _, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem empty (h : x.seen = ∅) (y : Sample U P) : Extends x y := by
  constructor <;> simp [Controller.Retains, h]

theorem trans (a : Extends x y) (b : Extends y z) : Extends x z :=
  ⟨a.retained.trans b.retained,
    fun i hi ↦ (b.keys i (a.retained i hi).1).trans (a.keys i hi),
    fun i hi ↦ (b.op i (a.retained i hi).1).trans (a.op i hi),
    fun i hi ↦ (b.past i (a.retained i hi).1).trans (a.past i hi),
    fun i hi ↦ (b.tree i (a.retained i hi).1).trans (a.tree i hi)⟩

theorem output (h : Extends x y) (hi : i ∈ x.seen) :
    (y.ops i).output y.keys (y.net.materialize (y.net.dag.past i)) =
    (x.ops i).output x.keys (x.net.materialize (x.net.dag.past i)) := by
  rw [h.tree i hi, h.op i hi, h.keys i hi]

theorem checks (h : Extends x y) (hi : i ∈ x.seen) :
    (y.ops i).checks y.keys (y.net.materialize (y.net.dag.past i)) =
    (x.ops i).checks x.keys (x.net.materialize (x.net.dag.past i)) := by
  rw [h.tree i hi, h.op i hi, h.keys i hi]

end Extends
end Proofs.BeeKEM.Security.Live
