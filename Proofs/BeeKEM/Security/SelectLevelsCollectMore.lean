module

public import Proofs.BeeKEM.Security.SelectLevelsCollectSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

variable {a b : List (Query U)} {g : DAG} {c i e o : Nat} {x : U}

theorem More.cons (h : More c g a b) (r : Query U) : More c g (r :: a) (r :: b) where
  update x i := by simp only [List.mem_cons,h.update]
  challenge x k i mem := List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (h.challenge x k i))
  leak y s mem := by
    rcases List.mem_cons.mp mem with now|later
    · exact .inl (List.mem_cons.mpr (.inl now))
    rcases h.leak y s later with old|⟨i,lt,up,view⟩
    · exact .inl (List.mem_cons_of_mem _ old)
    exact .inr ⟨i,lt,List.mem_cons_of_mem _ up,view⟩

theorem More.insert (h : More c g a b) (lt : c < e) (x : U) :
    More c g (.update x e :: .compromise x (g.atEvent e) :: a) (.update x e :: b) where
  update y i := by simp [h.update]
  challenge y k i mem := List.mem_cons_of_mem _ (h.challenge y k i (by simpa using mem))
  leak y s mem := by
    have m : Query.compromise y s = .compromise x (g.atEvent e) ∨ .compromise y s ∈ a :=
      List.mem_cons.mp ((List.mem_cons.mp mem).resolve_left (by simp))
    rcases m with now|later
    · obtain ⟨rfl,rfl⟩ := Query.compromise.inj now
      exact .inr ⟨e,lt,List.mem_cons_self,rfl⟩
    rcases h.leak y s later with old|⟨i,hi,up,view⟩
    · exact .inl (List.mem_cons_of_mem _ old)
    exact .inr ⟨i,hi,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ up),view⟩

structure Aligned (c : Nat) (t u : Transcript U) : Prop where
  dag : t.dag = u.dag
  log : More c t.dag t.log u.log
  guess : t.guess = u.guess

variable {s t : Transcript U} {V R : Type} {r : Request U} {ans : Answer V R}

theorem Aligned.record (ok : Aligned c s t) :
    Aligned c (s.record r ans) (t.record r ans) :=
  ⟨ok.dag,ok.log.cons _,ok.guess⟩

theorem Aligned.insert (ok : Aligned c s t) (leak : Answer V R)
    (rec : r.record ans = .update x e) (lt : c < e) (view : leak.seen = s.dag.atEvent e) :
    Aligned c ((s.record (.compromise x) leak).record r ans) (t.record r ans) := by
  refine ⟨ok.dag,?_,ok.guess⟩
  change More c s.dag (r.record ans :: .compromise x leak.seen :: s.log) (r.record ans :: t.log)
  rw [rec,view]
  exact ok.log.insert lt x

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
