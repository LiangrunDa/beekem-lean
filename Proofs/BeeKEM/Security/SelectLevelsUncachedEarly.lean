module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedNeeded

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

def Early (D : Data U Ω P n) (seed : Ω) (c k : Nat) (qs : List (Query U))
    (x : U) (s : View) (p : P.PK) :=
  (Scan.later qs s x (Scan.lastAdd qs s x) < k ∧ p = D.initial seed x) ∨
    ∃ i ∈ s, Query.update x i ∈ qs ∧ Scan.issuedAfter qs s x i < k ∧
      0 < i ∧ i ≤ c ∧ p = (D.tape seed x i).key 0

variable {seed : Ω} {qs front rest : List (Query U)} {s : View} {g : DAG}

theorem early_iff (log : Timing.Actual g qs) (time : Timing.Timeline g qs)
    (cut : qs = front ++ .compromise x s :: rest) (fresh : ¬ Available D seed c front p) :
    Held D seed k qs x s p ↔ Early D seed c k qs x s p := by
  obtain ⟨r,clock⟩ := time front x s rest cut
  have leak : Query.compromise x s ∈ qs := cut.symm ▸ List.mem_append_right _ List.mem_cons_self
  constructor
  · rintro (init|⟨i,mem,up,short,key⟩)
    · exact .inl init
    have pos := log.positive _ _ leak i mem
    refine .inr ⟨i,mem,up,short,pos,le_of_not_gt ?_,key⟩
    intro late
    have issued : Query.update x i ∈ front := by
      rw [cut,List.mem_append,List.mem_cons] at up
      exact up.resolve_right fun h ↦ (clock.inside i mem).not_ge
        (clock.later x i (h.resolve_left (fun eq ↦ nomatch eq)) pos).1
    exact fresh ⟨x,i,issued,late,key⟩
  rintro (init|⟨i,mem,up,short,_,_,key⟩)
  · exact .inl init
  exact .inr ⟨i,mem,up,short,key⟩

def Remaining (D : Data U Ω P n) (seed : Ω) (c k : Nat) (qs : List (Query U)) (p : P.PK) :=
  ∃ front x s rest, qs = front ++ .compromise x s :: rest ∧
    Early D seed c k qs x s p ∧ ¬ Available D seed c front p

theorem remaining_iff :
    p ∈ trace c D f k ω w A ↔ Remaining D ω.1 c k ((D.derived f).game.run A k w ω).log p := by
  rw [needed_iff]
  have log := Timing.actual_derived D k ω w A f
  have time := D.timeline_derived k ω w f A
  constructor
  · rintro ⟨front,x,s,rest,cut,has,no⟩
    exact ⟨front,x,s,rest,cut,(early_iff log time cut no).mp has,no⟩
  rintro ⟨front,x,s,rest,cut,has,no⟩
  exact ⟨front,x,s,rest,cut,(early_iff log time cut no).mpr has,no⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
