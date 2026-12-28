module

public import Proofs.BeeKEM.Security.LiveDerivedTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Diary

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n k q : Nat}

abbrev Directory (U : Type) := U → Nat → Option Nat

structure Book (U : Type) where
  index : Directory U
  dag : DAG
  seen : View
  closed : dag.Closed seen

def empty (U : Type) : Book U :=
  ⟨fun _ _ ↦ none,⟨fun _ ↦ ∅,by simp,by simp⟩,∅,by simp [DAG.Closed]⟩

variable [DecidableEq U]

def insertAt (src : Directory U) (a : U) (c e : Nat) : Directory U :=
  fun u j ↦ if u = a ∧ j = c then some e else src u j

def publish (B : Book U) (a : U) (c : Nat) (v : View)
    (sub : v ⊆ B.seen) (localView : B.dag.Closed v) : Book U where
  index := insertAt B.index a c (nextId B.seen)
  dag := grow B.dag B.seen v B.closed sub localView
  seen := insert (nextId B.seen) B.seen
  closed := by
    intro i hi
    apply Finset.Subset.trans _ (Finset.subset_insert _ _)
    change parents B.dag B.seen v i ⊆ B.seen
    rcases Finset.mem_insert.mp hi with rfl | old
    · rwa [parents_new]
    rw [parents_old _ _ old]
    exact B.closed _ old

def append (B : Book U) (reply : Reply U P) : Book U :=
  match reply with
  | .published c z =>
    if h : z.parents ⊆ B.seen ∧ (∀ j ∈ z.parents, B.dag.past j ⊆ z.parents) then
      publish B z.author c z.parents h.1 h.2
    else B
  | _ => B

def table (g : Group U P) : Book U :=
  ⟨g.index,g.whole.net.dag,g.whole.seen,g.whole.closed⟩

theorem index_publish (g : Group U P) (a : Action U P) (legal : a.Enabled (g.tree a.author)) :
    (g.publish a legal).index = insertAt g.index a.author (g.count a.author+1) g.rank := by
  funext x c
  by_cases same : x = a.author
  · subst x
    by_cases hit : c = g.count a.author+1
    · subst c
      exact (g.index_publish_new a legal).trans (ite_eq_left ⟨rfl,rfl⟩).symm
    rw [insertAt,ite_eq_right (fun h ↦ hit h.2),Group.index,Group.index,
      Group.base_publish,Group.sent_publish,ite_eq_left rfl]
    split
    · rename_i lo
      unfold Group.count at hit
      by_cases lt : c - g.base a.author - 1 < (g.sent a.author).length
      · exact List.getElem?_append_left lt
      rw [List.getElem?_eq_none (by simp only [List.length_append,List.length_singleton]; omega),
        List.getElem?_eq_none (by omega)]
    rfl
  rw [insertAt,ite_eq_right (fun h ↦ same h.1),Group.index,Group.index,
    Group.base_publish,Group.sent_publish,ite_eq_right same]

theorem table_publish (g : Group U P) (a : Action U P) (legal : a.Enabled (g.tree a.author)) :
    append (table g) (.published (g.count a.author+1) ((g.publish a legal).entry g.rank)) =
      table (g.publish a legal) := by
  rw [g.publish_entry,append]
  have ok : g.inbox a.author ⊆ g.whole.seen ∧
      ∀ j ∈ g.inbox a.author, g.whole.net.dag.past j ⊆ g.inbox a.author :=
    ⟨g.sub _,g.closed _⟩
  erw [dite_eq_left ok]
  conv_rhs => unfold table; rw [index_publish]
  rfl

theorem table_create (u : U) (p : P.PK) (K : Keys P) : table (Group.create u p K) = empty U := by
  have idx : (Group.create u p K).index = fun _ _ ↦ none := by
    funext x c
    cases h : (Group.create u p K).index x c with
    | none => rfl
    | some e => exact (Finset.notMem_empty _ (Group.index_sound h).1).elim
  rw [table,idx]
  rfl

end Diary
end Proofs.BeeKEM.Security.Live.Phase
