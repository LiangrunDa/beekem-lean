module

public import Proofs.BeeKEMVariants.D1.History.Birth
public import Proofs.BeeKEMVariants.D1.Protocol.Recovery
public import Proofs.BeeKEMVariants.D1.Controller.Closure

@[expose] public section

namespace BeeKEMVariants.Dynamic.Birth

open Heap Replay
open Proofs.BeeKEM.Variants.C1

section Edges

variable {B n : ℕ} {α : Type} {T : Tree B α} {d : Env B α} {e a : Fin B}
  {t : Layout (Fin B)}

private def reaches (T : Tree B α) (d : Env B α) (e : Fin B) : Child B → Prop
  | .skip => False
  | .leaf b => e = b
  | .fork b => Uses T d e b

private theorem uses_iff :
    Uses T d e a ↔ reaches T d e (T.edge false a d) ∨ reaches T d e (T.edge true a d) := by
  constructor
  · intro dep
    cases dep with
    | @base _ r h => cases r <;> simp [h, reaches]
    | @link _ r _ h rest => cases r <;> simp [h, reaches, rest]
  have step (r : Bool) (dep : reaches T d e (T.edge r a d)) : Uses T d e a := by
    cases edge : T.edge r a d with
    | skip => rw [edge] at dep; contradiction
    | leaf b =>
      rw [edge] at dep
      change e = b at dep
      subst b
      exact .base edge
    | fork b =>
      rw [edge] at dep
      exact .link edge dep
  exact fun h ↦ h.elim (step false) (step true)

private theorem reaches_dep {i : ℕ} (p : Points T t n d) (pos : 0 < i) (lt : i < 2*n) :
    reaches T d e (ptr (t i)) ↔ (t i).dep e := by
  by_cases inside : i < n
  · obtain ⟨a, atA, left, right⟩ := p.2 i (Finset.mem_Ico.mpr ⟨pos,inside⟩)
    rw [atA, ptr, reaches, Node.dep, uses_iff, left, right,
      reaches_dep (i := 2*i) p (by omega) (by omega),
      reaches_dep (i := 2*i+1) p (by omega) (by omega)]
  obtain ⟨a, atA⟩ := p.1 i (leaf_iff.mpr ⟨by omega,lt⟩)
  rw [atA]
  rfl
termination_by 2*n-i
decreasing_by all_goals omega

theorem uses_root (p : Points T t n d) (pos : 0 < n)
    (left : T.edge false a d = ptr (t 1)) (right : T.edge true a d = .skip) :
    Uses T d e a ↔ (t 1).dep e := by
  rw [uses_iff, left, right, reaches_dep p (by decide) (by omega), reaches, or_false]

end Edges

variable {Q M n i j k ctr : ℕ} {α U : Type} [DecidableEq U]
  {T : Tree (Q*(M+1)) α} {d : Env (Q*(M+1)) α} {b e : Addr Q M}
  {f : Fin Q → Bool} {q r z : Fin Q} {t : Layout (Symbol Q M)}
  {g h last : History U} {x u : U}

theorem lookup_source (hi : i ∈ g.seen) (birth : lookup f i = some q)
    (act : Active g.dag g.event (g.dag.atEvent i) x) :
    ∃ r ≤ q, lookup f (source act) = some r := by
  have inside := (Finset.mem_filter.mp (source_mem act)).1
  have pos := g.positive _ (g.dag.event_subset g.closed hi inside)
  have le : source act ≤ i := by
    rcases Finset.mem_insert.mp inside with eq | lt
    · exact eq.le
    exact (g.dag.ranked lt).le
  obtain ⟨yes, eq⟩ := lookup_iff.mp birth
  have bound : source act ≤ (issued f (q.val+1)).length := by
    rw [issued_step, ite_eq_left yes, List.length_append, List.length_singleton, ← eq]
    exact le
  obtain ⟨r, lt, hit⟩ := lookup_old pos bound
  exact ⟨r, Fin.le_def.mpr (Nat.le_of_lt_succ lt), hit⟩

namespace Archive

variable (ar : Archive T d b n (rename (project M f z) ∘ t))
    (fit : Roster.Fits (tag Q M) (Roster.roster g (g.dag.atEvent i)) n t)
    (pos : 0 < n) (hi : i ∈ g.seen) (birth : lookup f i = some q)
    (left : T.edge false (session M q) d = ptr (rename (project M f z) (t 1)))
    (right : T.edge true (session M q) d = .skip)

include ar fit pos hi birth left right

theorem uses_source :
    Uses T d e (session M q) ↔
      ∃ x, ∃ act : Active g.dag g.event (g.dag.atEvent i) x,
        ∃ r ≤ q, lookup f (source act) = some r ∧ e = member M r := by
  rw [uses_root ar.points pos left right, Function.comp_apply, rename_dep]
  constructor
  · rintro ⟨a,dep,eq⟩
    obtain ⟨x,act,rfl⟩ := (fit.root_event pos a).mp dep
    obtain ⟨r,le,hit⟩ := lookup_source hi birth act
    exact ⟨x,act,r,le,hit,eq.symm.trans (project_tag M z hit)⟩
  rintro ⟨x,act,r,_,hit,rfl⟩
  exact ⟨_,(fit.root_event pos _).mpr ⟨x,act,rfl⟩,project_tag M z hit⟩

theorem uses_event (row : lookup f j = some r) :
    Uses T d (member M r) (session M q) ↔ (t 1).dep (tag Q M j) := by
  rw [uses_root ar.points pos left right, Function.comp_apply]
  refine project_dep z ?_ row
  intro a dep
  obtain ⟨x,act,rfl⟩ := (fit.root_event pos a).mp dep
  obtain ⟨r,_,hit⟩ := lookup_source hi birth act
  exact ⟨_,r,rfl,hit⟩

open Proofs.BeeKEM.Security (Query BeePred)
open Proofs.BeeKEM.Security.PPT (Word)

variable {qs : List (Query U)} {sk : ℕ → Word} {w : Word}
    (old : g.Extends last) (log : Logged last.event last.seen qs)
    (safe : BeePred last.dag k qs) (asked : Query.challenge u ctr i ∈ qs)

include old log safe asked

theorem snapshot_excludes (snap : h.Extends last)
    (exposed : Query.compromise x (h.inbox x) ∈ qs)
    (key : (j,w) ∈ D1Recovery.store h x k sk) (row : lookup f j = some r) :
    ¬ Uses T d (member M r) (session M q) := by
  rw [ar.uses_event fit pos hi birth left right row]
  exact D1Recovery.snapshot_excludes old snap hi fit pos log safe asked exposed key

theorem id_excludes (snap : h.Extends last)
    (exposed : Query.compromise x (h.inbox x) ∈ qs)
    (held : j ∈ D1Recovery.ids h x k) (row : lookup f j = some r) :
    ¬ Uses T d (member M r) (session M q) := by
  exact ar.snapshot_excludes fit pos hi birth left right old log safe asked snap exposed
    (sk := fun _ ↦ []) (D1Recovery.store_mem.mpr ⟨held,rfl⟩) row

theorem disjoint {seen : Finset (Addr Q M)} (ord : Replay.Ordered T)
    (trace : ∀ a ∈ seen, ∃ h : History U, ∃ x j r,
      h.Extends last ∧ Query.compromise x (h.inbox x) ∈ qs ∧
      j ∈ D1Recovery.ids h x k ∧ lookup f j = some r ∧ a = member M r) :
    Disjoint (Controller.deps T d (session M q)) seen := by
  refine Finset.disjoint_left.mpr ?_
  intro a dep mem
  obtain ⟨h,x,j,r,snap,exposed,held,row,rfl⟩ := trace a mem
  exact ar.id_excludes fit pos hi birth left right old log safe asked snap exposed held row
    ((Controller.deps_iff ord).mp dep)

end Archive

end BeeKEMVariants.Dynamic.Birth
