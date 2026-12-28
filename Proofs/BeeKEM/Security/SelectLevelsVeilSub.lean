module

public import Proofs.BeeKEM.Security.SelectLevelsVeilStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

structure Sub (a b : List (Query U)) : Prop where
  update : ∀ x i, Query.update x i ∈ a ↔ Query.update x i ∈ b
  challenge : ∀ x c i, Query.challenge x c i ∈ a → Query.challenge x c i ∈ b
  compromise : ∀ x s, Query.compromise x s ∈ a → Query.compromise x s ∈ b

variable {a b : List (Query U)} {g : DAG} {x : U}

theorem Sub.cons (sub : Sub a b) {e t : Query U}
    (eq : e = t ∨ ∃ y s, e = .create y 0 ∧ t = .compromise y s) : Sub (e :: a) (t :: b) := by
  rcases eq with rfl | ⟨y,s,rfl,rfl⟩
  · exact ⟨fun z i ↦ by simp only [List.mem_cons,sub.update],
      fun z c i h ↦ List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (sub.challenge z c i)),
      fun z w h ↦ List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (sub.compromise z w))⟩
  · refine ⟨fun z i ↦ by simp [sub.update],fun z c i h ↦ ?_,fun z w h ↦ ?_⟩
    · exact List.mem_cons_of_mem _ (sub.challenge z c i (by simpa using h))
    · exact List.mem_cons_of_mem _ (sub.compromise z w (by simpa using h))

theorem Sub.chain (sub : Sub a b) {f : Fin k → Nat} (ok : UpdateChain g b x f) :
    UpdateChain g a x f :=
  ⟨fun i ↦ (sub.update x _).mpr (ok.present i),ok.ordered⟩

theorem Sub.safe (sub : Sub a b) (ok : BeePred g k b) : BeePred g k a := by
  intro z c i hc y s hs o ho
  have seen : o ∈ ctou g b s := by
    simpa only [ctou,Set.mem_ofPred_eq,LatestAt,IsUpdate,sub.update] using ho
  rcases ok z c i (sub.challenge z c i hc) y s (sub.compromise y s hs) o seen with
    ⟨pos,f,chain,h⟩ | ⟨r,mem,h⟩ | ⟨pos,f,chain,h⟩
  · exact .inl ⟨pos,f,sub.chain chain,h⟩
  · exact .inr (.inl ⟨r,(sub.update y _).mpr mem,h⟩)
  · exact .inr (.inr ⟨pos,f,sub.chain chain,h⟩)

structure Aligned (s t : Transcript U) : Prop where
  dag : s.dag = t.dag
  log : Sub s.log t.log
  guess : s.guess = t.guess
  auto : s.autoWin = t.autoWin

variable {s t : Transcript U}

theorem Aligned.record {S Y : Type} {r w : Request U} {e f : Answer S Y}
    (same : Aligned s t) (auto : e.autoWin = f.autoWin)
    (eq : r.record e = w.record f ∨
      ∃ y v, r.record e = .create y 0 ∧ w.record f = .compromise y v) :
    Aligned (s.record r e) (t.record w f) :=
  ⟨same.dag,same.log.cons eq,same.guess,congrArg₂ (· || ·) auto same.auto⟩

theorem Aligned.accept (same : Aligned s t) {b : Bool} (hit : Game.Accept k b t) :
    Game.Accept k b s := by
  refine ⟨?_,same.guess.trans hit.2⟩
  rw [same.dag]
  exact same.log.safe hit.1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veil
