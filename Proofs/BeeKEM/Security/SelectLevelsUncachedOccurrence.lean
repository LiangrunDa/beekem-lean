module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedTouch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable {x : U} {p : P.PK} {c : Nat}
    {v : Frame U Ω P n} {l : List P.PK} {vs : List (Frame U Ω P n)}

def Collected (c : Nat) (p : P.PK) (v : Frame U Ω P n) :=
  ∃ u, Collect.probe c v.request v.answer.reply = some (u,p)

theorem advance_iff :
    p ∈ Collect.advance c l v.request v.answer.reply ↔ p ∈ l ∨ Collected c p v := by
  unfold Collect.advance Collected
  cases Collect.probe c v.request v.answer.reply with
  | none => simp
  | some pair =>
    rcases pair with ⟨u,y⟩
    simp [or_comm,eq_comm]

theorem occurs :
    p ∈ stream c l vs ↔
      ∃ pre v tail, vs = pre ++ v :: tail ∧
        p ∈ FirstKey.offered v.request v.answer.reply ∧ p ∉ l ∧
        ∀ u ∈ pre, ¬ Collected c p u := by
  induction vs generalizing l with
  | nil =>
    simp only [stream,List.not_mem_nil,false_iff]
    rintro ⟨pre,v,tail,h,_⟩
    simp at h
  | cons w vs ih =>
    rw [stream,List.mem_append,mem_missing,ih]
    constructor
    · rintro (⟨now,fresh⟩|⟨pre,v,tail,eq,mem,fresh,none⟩)
      · exact ⟨[],w,vs,rfl,now,fresh,by simp⟩
      rw [advance_iff,not_or] at fresh
      refine ⟨w::pre,v,tail,congrArg (List.cons w) eq,mem,fresh.1,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|old
      · exact fresh.2
      exact none _ old
    rintro ⟨_|⟨u,pre⟩,v,tail,eq,mem,fresh,none⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact .inl ⟨mem,fresh⟩
    obtain ⟨rfl,e⟩ := List.cons.inj eq
    exact .inr ⟨pre,v,tail,e,mem,fun h ↦ (advance_iff.mp h).elim fresh
      (none _ List.mem_cons_self),fun y hy ↦ none y (List.mem_cons_of_mem _ hy)⟩

theorem who (mem : p ∈ FirstKey.offered v.request v.answer.reply) :
    ∃ x, v.request = .compromise x := by
  cases req : v.request with
  | compromise x => exact ⟨x,rfl⟩
  | _ => simp [req,FirstKey.offered] at mem

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
