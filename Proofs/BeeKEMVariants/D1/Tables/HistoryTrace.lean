module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryWalk

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

variable [DecidableEq V] {G : Graph V} {roots more xs ys : List V} {z mid out : Cursor V}

structure Trace (G : Graph V) (roots : List V) (z out : Cursor V) (xs : List V) : Prop where
  adds : Adds G z.done xs out.done
  ready : ∀ u ∈ roots, out.done u = true
  within : ∀ u ∈ xs, ∃ v ∈ roots, Under G u v
  closed : out.closed = xs.reverse ++ z.closed
  first : out.entered.Perm (xs ++ z.entered)
  visits : out.visits = z.visits + roots.length + edges G xs
  origin : ∀ u ∈ xs, u ∈ roots ∨ ∃ p ∈ xs, u ∈ G.refs p

theorem Trace.append (a : Trace G roots z mid xs) (b : Trace G more mid out ys) :
    Trace G (roots ++ more) z out (xs ++ ys) := by
  refine ⟨a.adds.append b.adds,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (fun h ↦ b.adds.old (a.ready _ h)) (b.ready _)
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨r,p,w⟩ := a.within _ h
      exact ⟨r,List.mem_append_left _ p,w⟩
    obtain ⟨r,p,w⟩ := b.within _ h
    exact ⟨r,List.mem_append_right _ p,w⟩
  · rw [b.closed,a.closed,List.reverse_append,List.append_assoc]
  · have perm := b.first.trans (a.first.append_left ys)
    rw [← List.append_assoc] at perm
    exact perm.trans (List.perm_append_comm.append_right _)
  · rw [b.visits,a.visits,List.length_append,edges_append]
    omega
  intro u hu
  rcases List.mem_append.mp hu with h | h
  · rcases a.origin u h with root | ⟨p,mem,edge⟩
    · exact .inl (List.mem_append_left _ root)
    exact .inr ⟨p,List.mem_append_left _ mem,edge⟩
  rcases b.origin u h with root | ⟨p,mem,edge⟩
  · exact .inl (List.mem_append_right _ root)
  exact .inr ⟨p,List.mem_append_right _ mem,edge⟩

theorem Trace.skip (G : Graph V) (v : V) (z : Cursor V) (hit : z.done v = true) :
    Trace G [v] z (HistoryPull.skip z) [] := by
  refine ⟨.nil _,?_,by simp,rfl,List.Perm.refl _,rfl,by simp⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  exact hit

theorem Trace.finish (v : V) (fresh : z.done v = false)
    (deps : Trace G (G.refs v) (enter z v) mid xs) :
    Trace G [v] z (close mid v) (xs ++ [v]) := by
  have absent : v ∉ xs := by
    intro bad
    obtain ⟨p,hp,path⟩ := deps.within _ bad
    exact G.wf.transGen.irrefl.irrefl v (Relation.TransGen.tail' path hp)
  have miss : mid.done v = false := by
    rw [Bool.eq_false_iff,Ne,deps.adds.done]
    simp [enter,fresh,absent]
  refine ⟨deps.adds.append (.cons miss deps.ready (.nil _)),?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact (marked_iff ..).mpr (.inr rfl)
  · intro u hu
    refine ⟨v, List.mem_singleton_self _, ?_⟩
    rcases List.mem_append.mp hu with earlier | same
    · obtain ⟨p,hp,path⟩ := deps.within _ earlier
      exact path.tail hp
    obtain rfl := List.mem_singleton.mp same
    exact .refl
  · simp [close,deps.closed,enter]
  · rw [List.append_assoc]
    exact deps.first
  · simp only [close,deps.visits,enter,edges_append,List.length_singleton]
    have one : edges G [v] = (G.refs v).length := by simp [edges]
    omega
  intro u hu
  rcases List.mem_append.mp hu with prior | same
  · rcases deps.origin _ prior with first | ⟨p,mem,edge⟩
    · exact .inr ⟨v,by simp,first⟩
    exact .inr ⟨p,List.mem_append_left _ mem,edge⟩
  exact .inl same

theorem children_trace (G : Graph V) (roots : List V) (z : Cursor V)
    (ready : ∀ v ∈ roots, ∀ w, ∃ xs, Trace G [v] w (visit G ⟨v⟩ w) xs) :
    ∃ xs, Trace G roots z (children G roots z) xs := by
  induction roots generalizing z with
  | nil => exact ⟨[], .mk (.nil _) (by simp) (by simp) rfl (List.Perm.refl _) rfl (by simp)⟩
  | cons v vs ih =>
    obtain ⟨xs,a⟩ := ready _ List.mem_cons_self z
    obtain ⟨ys,b⟩ := ih (visit G ⟨v⟩ z) fun w hw ↦ ready w (List.mem_cons_of_mem _ hw)
    exact ⟨_,a.append b⟩

theorem visit_trace (G : Graph V) (v : V) (z : Cursor V) :
    ∃ xs, Trace G [v] z (visit G ⟨v⟩ z) xs := by
  induction v using G.wf.induction generalizing z with
  | h v ih =>
    rw [visit_eq]
    by_cases hit : z.done v = true
    · rw [ite_eq_left hit]
      exact ⟨[],Trace.skip G v z hit⟩
    rw [ite_eq_right hit]
    obtain ⟨xs,deps⟩ := children_trace G (G.refs v) (enter z v) ih
    exact ⟨_,Trace.finish v (Bool.eq_false_iff.mpr hit) deps⟩

end BeeKEMVariants.Dynamic.HistoryPull
