module

public import Proofs.BeeKEM.Security.PhaseOpeningSyntax
public import Proofs.BeeKEM.Security.PhaseOpeningInterval
public import Proofs.BeeKEM.Security.PhasePassingCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open Wide.Select.Common.Pack

variable {P : Suite} {v : BeeKEM.Sample (User m) P}

theorem start_closed {U : Type} {a : U} {pre post : List (Query U)}
    (order : Serial 1 (pre ++ Query.update a e :: post))
    (first : ∀ b, Note.invite b ∉ pre.map note)
    (stayed : Note.invite a ∉ post.map note) :
    (∀ j, 0 < j → j < e → ∀ x y, Query.add x y j ∉ pre ++ Query.update a e :: post) ∧
    ∀ x j, 0 < j → Query.add x a j ∉ pre ++ Query.update a e :: post := by
  have earlier : ∀ x y j, 0 < j → Query.add x y j ∉ pre :=
    fun x y j pos h ↦ first y (List.mem_map.mpr ⟨_, h, invite pos⟩)
  constructor
  · rw [List.append_cons] at order
    obtain ⟨d,_,le,gt⟩ := Passing.separate order
    have small : e ≤ d := le (.update a e) (by simp)
    intro j pos lt x y mem
    rcases List.mem_append.mp mem with before | tail
    · exact earlier x y j pos before
    have large : d < j := gt _ ((List.mem_cons.mp tail).resolve_left (by simp)) pos
    exact large.not_ge (lt.le.trans small)
  intro x j pos mem
  rcases List.mem_append.mp mem with before | tail
  · exact earlier x a j pos before
  exact stayed (List.mem_map.mpr ⟨_, (List.mem_cons.mp tail).resolve_left (by simp), invite pos⟩)

theorem Split.boundary {pre post : List (Query (User m))}
    (split : Split x (pre.map note) (post.map note)) (pos : 0 < e)
    (order : Serial 1 (pre ++ Query.update x e :: post))
    (early : (pre ++ Query.update x e :: post).Pairwise Earlier) (c : Nat) :
    Boundary (pre ++ Query.update x e :: post) x e c := by
  obtain ⟨first,stayed⟩ := start_closed order split.first split.stayed
  refine ⟨pos,by simp,first,stayed,?_⟩
  intro b s leak
  rcases List.mem_append.mp leak with before | tail
  · exact .inr ⟨split.single b (List.mem_map.mpr ⟨_,before,rfl⟩),
      (List.pairwise_append.mp early).2.2 _ before _ List.mem_cons_self _ _ rfl pos⟩
  exact (split.later b (List.mem_map.mpr ⟨_,(List.mem_cons.mp tail).resolve_left (by simp),rfl⟩)).elim

theorem Legal.cases_boundary (ok : Legal (qs.map note)) (order : Serial 1 qs)
    (early : qs.Pairwise Earlier) (c : Nat) :
    Interval.Late qs c ∨ ∃ x e, Boundary qs x e c := by
  rcases ok with none | ⟨x,pre,post,eq,split⟩
  · exact .inl fun b s leak ↦ (none b (List.mem_map.mpr ⟨_,leak,rfl⟩)).elim
  obtain ⟨left,right,rfl,rfl,last⟩ := List.map_eq_append_iff.mp eq
  rcases right with _ | ⟨r,right⟩
  · contradiction
  obtain ⟨mark,rfl⟩ := List.cons.inj last
  obtain ⟨e,pos,rfl⟩ := updated mark
  exact .inr ⟨x,e,split.boundary pos order early c⟩

theorem Legal.good (ok : Legal (t.log.map note)) (order : Serial 1 t.log)
    (early : t.log.Pairwise Earlier) (aligned : Roster.Aligned v t.dag t.log)
    (byAuthor : Ordered v) (entries : Timing.EntryLog t.dag t.log)
    (target : IsUpdate t.log (i.val+1)) : Interval.Good i t := by
  rcases ok.cases_boundary order early (i.val+1) with late | ⟨x,e,cut⟩
  · exact .inl late
  exact cut.good aligned byAuthor entries target

end Opening
end Proofs.BeeKEM.Security.Live.Phase
