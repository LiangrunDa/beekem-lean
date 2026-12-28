module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedHeld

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

variable {D : Data U Ω P n} {f : Transform Ω n} {k c : Nat}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Veil.Player U P n}
    {v u : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {x : U} {p : P.PK}

def Available (D : Data U Ω P n) (seed : Ω) (c : Nat) (qs : List (Query U)) (p : P.PK) :=
  ∃ x i, Query.update x i ∈ qs ∧ c < i ∧ p = (D.tape seed x i).key 0

def Needed (D : Data U Ω P n) (seed : Ω) (c k : Nat) (qs : List (Query U)) (p : P.PK) :=
  ∃ front x s rest, qs = front ++ .compromise x s :: rest ∧
    Held D seed k qs x s p ∧ ¬ Available D seed c front p

theorem available_iff
    (part : journal (D.derived f).game k ω w A = pre ++ tail) :
    Available D ω.1 c (pre.map Frame.log) p ↔ ∃ u ∈ pre, Collected c p u := by
  have before {u : Frame U Ω P n} (mem : u ∈ pre) :
      u ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_left _ mem
  constructor
  · rintro ⟨x,i,up,late,eq⟩
    obtain ⟨u,mem,hit⟩ := List.mem_map.mp up
    exact ⟨u,mem,(collected_iff (before mem)).mpr ⟨x,i,hit,late,eq⟩⟩
  rintro ⟨u,mem,hit⟩
  obtain ⟨x,i,eq,late,key⟩ := (collected_iff (before mem)).mp hit
  exact ⟨x,i,List.mem_map.mpr ⟨u,mem,eq⟩,late,key⟩

theorem needed_iff :
    p ∈ trace c D f k ω w A ↔ Needed D ω.1 c k ((D.derived f).game.run A k w ω).log p := by
  rw [trace,occurs]
  constructor
  · rintro ⟨pre,v,tail,part,mem,_,none⟩
    obtain ⟨x,s,eq,key⟩ := (offered_iff part).mp mem
    refine ⟨pre.map Frame.log,x,s,tail.map Frame.log,?_,key,?_⟩
    · rw [← journal_log,part,List.map_append,List.map_cons,eq]
    rw [available_iff part]
    exact fun ⟨u,h,col⟩ ↦ none u h col
  rintro ⟨front,x,s,rest,eq,key,no⟩
  rw [← journal_log] at eq
  obtain ⟨pre,mid,part,h,h'⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨v,tail,rfl,hit,_⟩ := List.map_eq_cons_iff.mp h'
  rw [← h,available_iff part] at no
  exact ⟨pre,v,tail,part,(offered_iff part).mpr ⟨x,s,hit,key⟩,
    List.not_mem_nil,fun u hu got ↦ no ⟨u,hu,got⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
