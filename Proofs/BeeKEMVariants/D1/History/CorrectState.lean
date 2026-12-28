module

public import Proofs.BeeKEMVariants.D1.History.RecoverJudge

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

structure State (M : ℕ) where
  seen : View
  key : Fin M → Option ℕ
  head : Option ℕ
  tree : Option (Stage.Version 1 M)
  output : Option ℕ

def State.Member (v : State M) (x : Fin M) : Prop := ∃ j, v.key x = some j

def sessionId (i : ℕ) (a : Variants.C1.Event (Fin M)) : Option ℕ :=
  a.row.map fun _ ↦ i

def materialize (g : Variants.C1.History (Fin M)) (s : View) : State M :=
  let top := priorVersion g s
  ⟨s, address g s, top, top.map (layout g), top.bind fun i ↦ sessionId i (g.event i)⟩

def receive (g : Variants.C1.History (Fin M)) (xs : List ℕ) :=
  materialize g xs.toFinset

def historical (g : Variants.C1.History (Fin M)) (i : ℕ) :=
  materialize g (g.dag.atEvent i)

theorem member_iff : (materialize g s).Member x ↔ Active g.dag g.event s x :=
  address_exists

theorem sessionId_some : sessionId i a = some j ↔ a.row.isSome ∧ i = j := by
  cases a <;> simp [sessionId,Variants.C1.Event.row]

theorem head_iff : (materialize g s).head = some i ↔ s = g.dag.atEvent i :=
  prior_iff

theorem head_empty (g : Variants.C1.History (Fin M)) : priorVersion g ∅ = none := by
  cases eq : priorVersion g ∅ with
  | none => rfl
  | some i => exact False.elim (Finset.notMem_empty _ (prior_mem eq))

theorem head_merge (fork : g.dag.Fork s) : priorVersion g s = none := by
  cases eq : priorVersion g s with
  | none => rfl
  | some i => exact False.elim (fork.2 i (prior_mem eq) (prior_iff.mp eq))

theorem head_single (ne : s.Nonempty) (one : ¬ g.dag.Fork s) :
    ∃! i, i ∈ s ∧ s = g.dag.atEvent i := by
  by_cases hit : ∃ i ∈ s, s = g.dag.atEvent i
  · obtain ⟨i,mem,eq⟩ := hit
    exact ⟨i,⟨mem,eq⟩,fun j hj ↦ Option.some.inj
      ((prior_iff.mpr hj.2).symm.trans (prior_iff.mpr eq))⟩
  exact False.elim (one ⟨ne,fun i hi eq ↦ hit ⟨i,hi,eq⟩⟩)

theorem event_state (g : Variants.C1.History (Fin M)) (i : ℕ) :
    historical g i = ⟨g.dag.atEvent i,address g (g.dag.atEvent i),some i,
      some (layout g i),sessionId i (g.event i)⟩ := by
  simp only [historical,materialize,prior_iff.mpr (rfl : g.dag.atEvent i = _)]
  rfl

structure Single (c : Stage.Index Q M) (s : View) (i : ℕ) : Prop where
  view : s = c.state.hist.dag.atEvent i
  id : (materialize c.state.hist s).head = some i
  shape : (materialize c.state.hist s).tree = some (scrub (c.book i))
  session : (materialize c.state.hist s).output = sessionId i (c.state.hist.event i)
  valid : (c.book i).ok (roster c.state.hist s)
  positive : 0 < (c.book i).n
  width : (c.book i).n ≤ M
  exacts : ∀ e, ((c.book i).nodes 1).dep e ↔
    ∃ x j, (materialize c.state.hist s).key x = some j ∧ e = tag Q M j

structure WellFormed (c : Stage.Index Q M) (s : View) : Prop where
  closed : c.state.hist.dag.Closed s
  known : s ⊆ c.state.hist.seen
  members : ∀ x, (materialize c.state.hist s).Member x ↔
    Active c.state.hist.dag c.state.hist.event s x
  source : ∀ x i, (materialize c.state.hist s).key x = some i →
    i ∈ s ∧ (c.state.hist.event i).row = some x ∧
      ∀ j ∈ rows c.state.hist.event s x, j ≤ i
  unique : ∀ x y i, (materialize c.state.hist s).key x = some i →
    (materialize c.state.hist s).key y = some i → x = y
  empty : s = ∅ → materialize c.state.hist s = ⟨∅,fun _ ↦ none,none,none,none⟩
  fork : c.state.hist.dag.Fork s →
    materialize c.state.hist s = ⟨s,address c.state.hist s,none,none,none⟩
  single : s.Nonempty → ¬ c.state.hist.dag.Fork s → ∃! i, Single c s i

theorem state_empty (g : Variants.C1.History (Fin M)) :
    materialize g ∅ = ⟨∅,fun _ ↦ none,none,none,none⟩ := by
  have empty : address g ∅ = fun _ ↦ none := by
    funext x
    apply address_none.mpr
    intro active
    obtain ⟨j,hj⟩ := active_rows active
    exact Finset.notMem_empty j (Finset.mem_filter.mp hj).1
  simp only [materialize,head_empty,empty]
  rfl

theorem state_fork (fork : g.dag.Fork s) :
    materialize g s = ⟨s,address g s,none,none,none⟩ := by
  simp only [materialize,head_merge fork]
  rfl

section Prefix

variable (run : Trace Q M α β γ A)

theorem single (le : n ≤ Q) (mem : i ∈ (run.base n).state.hist.seen) :
    Single (run.base n) ((run.base n).state.hist.dag.atEvent i) i := by
  have fit := (run.sound n le).cat i mem
  have pos : 0 < ((run.base n).book i).n := by
    obtain ⟨q,_⟩ := (run.sound n le).old mem
    obtain ⟨_,_,pub,_,book,_⟩ := from_history run q n le i mem
    rw [book]
    exact run.positive pub
  refine ⟨rfl,head_iff.mpr rfl,?_,?_,fit,pos,Stage.Version.size fit,?_⟩
  · rw [← layout_trace run n le i mem]
    exact congrArg State.tree (event_state _ _)
  · exact congrArg State.output (event_state _ _)
  intro e
  rw [fit.root_event pos]
  constructor
  · rintro ⟨x,act,rfl⟩
    exact ⟨x,_,address_source act,rfl⟩
  rintro ⟨x,j,hit,rfl⟩
  have act := (address_iff.mp hit).1
  exact ⟨x,act,congrArg _ (Option.some.inj (hit.symm.trans (address_source act)))⟩

theorem wellFormed (le : n ≤ Q) (sub : s ⊆ (run.base n).state.hist.seen)
    (closed : (run.base n).state.hist.dag.Closed s) : WellFormed (run.base n) s := by
  refine ⟨closed,sub,fun _ ↦ member_iff,?_,fun _ _ _ ↦ address_unique,
    fun eq ↦ eq.symm ▸ state_empty _,fun hf ↦ state_fork hf,?_⟩
  · intro x i hit
    obtain ⟨mem,row,_,last⟩ := address_row hit
    exact ⟨mem,row,last⟩
  intro ne one
  obtain ⟨i,⟨mem,eq⟩,_⟩ := head_single ne one
  refine ⟨i,?_,?_⟩
  · rw [eq]
    exact single run le (sub mem)
  exact fun j hj ↦ Option.some.inj (hj.id.symm.trans (head_iff.mpr eq))

end Prefix

def previous (g : Variants.C1.History (Fin M)) (s : View) : View :=
  (structuralDAG g.dag g.event).prior (structuralView g.event s)

def batch (g : Variants.C1.History (Fin M)) (s : View) : View :=
  (structuralDAG g.dag g.event).batch (structuralView g.event s)

def Merge (g : Variants.C1.History (Fin M)) (s : View) : Prop :=
  (materialize g s).output = none ∧ (materialize g s).tree = none ∧
    ∀ x, (materialize g s).Member x ↔
      ((materialize g (previous g s)).Member x ∨ ∃ j ∈ batch g s, g.event j = .join x) ∧
        ¬ ∃ j ∈ batch g s, ∃ y, g.event j = .remove y x

theorem member_batch (g : Variants.C1.History (Fin M)) (s : View) (x : Fin M) :
    (materialize g s).Member x ↔
      ((materialize g (previous g s)).Member x ∨ ∃ j ∈ batch g s, g.event j = .join x) ∧
        ¬ ∃ j ∈ batch g s, ∃ y, g.event j = .remove y x := by
  have eq : structuralView g.event (previous g s) = previous g s := by
    exact Finset.filter_true_of_mem fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  rw [member_iff,member_iff,Active,Active,eq]
  by_cases ne : (structuralView g.event s).Nonempty
  · conv_lhs => rw [Variants.C1.Member, dite_eq_left ne]
    rfl
  have emp := Finset.not_nonempty_iff_eq_empty.mp ne
  have empty : ¬ Variants.C1.Member (structuralDAG g.dag g.event) g.event ∅ x := by
    rw [Variants.C1.Member,dite_eq_right (by simp)]
    simp
  simp [previous,batch,emp,DAG.prior,DAG.batch,empty]

theorem merge (fork : g.dag.Fork s) : Merge g s :=
  ⟨congrArg State.output (state_fork fork),congrArg State.tree (state_fork fork),member_batch _ _⟩

theorem stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    materialize h s = materialize g s := by
  have eq : address h s = address g s := funext (address_stable ext sub)
  simp only [materialize,eq,prior_stable ext sub]
  cases hit : priorVersion g s with
  | none => rfl
  | some i =>
    have mem := sub (prior_mem hit)
    simp [layout_stable ext mem,ext.event _ mem]

theorem local_state (d : Stage.Public Q M α γ) (x : Fin M) (held : Held β)
    (sub : s ⊆ d.idx.state.hist.inbox x) :
    materialize (localHistory (snapshot_coherent d x held)) s =
      materialize d.idx.state.hist s :=
  (stable (local_extends d x held) sub).symm

theorem agree (g : Variants.C1.History (Fin M)) (xs : List ℕ) (eq : xs.toFinset = s) :
    receive g xs = materialize g s := congrArg (materialize g) eq

end BeeKEMVariants.Dynamic.D1Correct
end
