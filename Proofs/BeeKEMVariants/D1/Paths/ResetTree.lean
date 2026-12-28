module

public import Proofs.BeeKEMVariants.D1.Paths.ResetLeaves

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Reset
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster D1Path

variable {K : Type} {M Q i j : ℕ} {q : Fin Q} {xs : List ℕ} {read : Reader M K}
  {g : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)}
  {w : Version Q M} {db : Book Q M}

structure Result (Q M : ℕ) (K : Type) where
  size : ℕ
  rows : List (Row M K)
  reads : ℕ
  work : Work (Symbol Q M)

def make (q : Fin Q) (read : Reader M K) (xs : List ℕ) : Result Q M K :=
  let n := xs.length
  let p := prepare (tag Q M) read n xs []
  let w := fill (names M q) (.leaf (tag Q M 0)) (n-1) ⟨p.front,[],0⟩
  ⟨n,p.rows,p.reads,w⟩

def layout (q : Fin Q) (M : ℕ) (xs : List ℕ) : Version Q M :=
  ⟨xs.length,Roster.rebuild (tag Q M) (names M q) xs,parents xs.length⟩

structure Rebuilt (q : Fin Q) (read : Reader M K) (xs : List ℕ)
    (w : Version Q M) (z : Result Q M K) : Prop where
  size : z.size = w.n
  length : xs.length = w.n
  dirty : w.dirty = parents w.n
  wired : Wired w.n w.nodes
  output : Correct z.work.out w.nodes (names M q) w.dirty
  rows : z.rows.map Row.born = xs
  exactRow : ∀ r, r ∈ z.rows ↔ r.slot ∈ leaves w.n ∧
    w.nodes r.slot = .leaf (tag Q M r.born) ∧
    r.owner = (read r.born).1 ∧ r.key = (read r.born).2
  reads : z.reads = w.n
  moved : z.work.moved = w.n - 1
  pops : z.work.pops = 2*(w.n-1)+1
  pushes : z.work.pushes = w.n-1

theorem make_spec (q : Fin Q) (read : Reader M K) (xs : List ℕ) :
    Rebuilt q read xs (layout q M xs) (make q read xs) := by
  have b := prepare_tally (tag Q M) read xs.length xs []
  have full :
      let z := make q read xs
      Correct z.work.out (Roster.rebuild (tag Q M) (names M q) xs) (names M q)
        (parents xs.length) ∧ z.work.moved = xs.length-1 ∧
      z.work.pops = 2*(xs.length-1)+1 ∧ z.work.pushes = xs.length-1 := by
    cases h : xs.length with
    | zero =>
      have nil := List.length_eq_zero_iff.mp h
      subst xs
      have root : Roster.rebuild (tag Q M) (names M q) [] 1 = .leaf (tag Q M 0) := by
        rw [Roster.rebuild,build_leaf _ (by simp)]
        rfl
      have eq := empty (Roster.rebuild (tag Q M) (names M q) []) (names M q)
      rw [root] at eq
      have no : parents 0 = ∅ := by simp [parents]
      rw [no]
      exact ⟨eq,rfl,rfl,rfl⟩
    | succ k =>
      let t := Roster.rebuild (tag Q M) (names M q) xs
      let p := prepare (tag Q M) read xs.length xs []
      let f : Queue (Node (Symbol Q M)) := ⟨p.front,[],0⟩
      have queue : f.items = block t (k+1) (k+1) := by
        rw [← h]
        simpa only [f,Queue.items,List.reverse_nil,List.append_nil] using
          all_front (tag Q M) read (names M q) xs
      have formed : Formed k t (names M q) := by
        intro i hi
        rw [← h] at hi
        exact fork_eq i hi hi
      have done := fill_spec (.leaf (tag Q M 0)) queue formed
      change Correct (fill (names M q) _ (xs.length-1) f).out _ _ _ ∧ _
      have sub : xs.length-1 = k := by omega
      dsimp only [make]
      rw [sub]
      simpa only [f,Queue.potential,List.length_nil,Nat.zero_add,Nat.add_zero,
        Nat.add_sub_cancel] using done
  exact ⟨rfl,rfl,rfl,full_rebuild _ _ _,full.1,b.1,
    row_spec (tag Q M) read (names M q) xs,b.2,full.2.1,full.2.2.1,full.2.2.2⟩

theorem reset_spec (q : Fin Q) (read : Reader M K)
    (input : xs = listAt (g.publish a) (post g a)) :
    Rebuilt q read xs (reset q g a) (make q read xs) := by
  subst xs
  exact make_spec q read _

theorem publish_spec (q : Fin Q) (read : Reader M K)
    (source : sourceVersion db g a.author = none)
    (input : xs = listAt (g.publish a) (post g a)) :
    Rebuilt q read xs (publish db q g a) (make q read xs) := by
  rw [publish,source]
  exact reset_spec q read input

theorem no_source (db : Book Q M) (g : Variants.C1.History (Fin M)) (x : Fin M) :
    sourceVersion db g x = none ↔ g.inbox x = ∅ ∨ g.dag.Fork (g.inbox x) := by
  constructor
  · intro h
    by_cases ne : (g.inbox x).Nonempty
    · right
      by_contra hf
      obtain ⟨j,_,eq⟩ := single_uses_old db g x ne hf
      rw [h] at eq
      contradiction
    exact .inl (Finset.not_nonempty_iff_eq_empty.mp ne)
  intro h
  cases e : sourceVersion db g x with
  | none => rfl
  | some v =>
    obtain ⟨j,_,eq,_⟩ := sourced e
    have mem : j ∈ g.inbox x := by rw [eq]; exact Finset.mem_insert_self ..
    rcases h with nil | fork
    · rw [nil] at mem
      exact False.elim (Finset.notMem_empty _ mem)
    exact False.elim (fork.2 j mem eq)

end BeeKEMVariants.Dynamic.D1Reset
