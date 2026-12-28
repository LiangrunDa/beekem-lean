module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedSupply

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

def Origin (D : Data U Ω P n) (seed : Ω) (c : Nat) (qs : List (Query U)) (p : P.PK) :=
  ∃ x s, Query.compromise x s ∈ qs ∧
    (p = D.initial seed x ∨
      ∃ i ∈ s, Query.update x i ∈ qs ∧ 0 < i ∧ i ≤ c ∧ p = (D.tape seed x i).key 0)

theorem source (mem : p ∈ trace c D f k ω w A) :
    Origin D ω.1 c ((D.derived f).game.run A k w ω).log p := by
  obtain ⟨pre,v,tail,part,hit,_,fresh⟩ := occurs.mp mem
  obtain ⟨x,req⟩ := who hit
  have present : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  have recorded : v.log = .compromise x (v.before.1.1.inbox x) := by
    unfold journal at present
    dsimp only at present
    rw [Frame.log,frame_eq present,req]
    rfl
  unfold Origin
  rw [← journal_log]
  refine ⟨x,_,List.mem_map.mpr ⟨v,present,recorded⟩,?_⟩
  rcases offered_personal part req hit with init|⟨i,seen,has,key⟩
  · have seed : v.before.1.1.seed = ω.1 := (prefix_state part).progress.seed
    rw [seed] at init
    exact .inl init
  rcases uncollected part fresh seen key with init|⟨up,info⟩
  · exact .inl init
  rw [part,List.map_append]
  exact .inr ⟨i,has,List.mem_append_left _ up,info⟩

theorem pivotal_source (fill : P.SK) (b : Nat)
    (changed : (D.derived f).game.run (player fill c k (b+1) A) k w ω ≠
      (D.derived f).game.run (player fill c k b A) k w ω) :
    ∃ p, (trace c D f k ω w A).eraseDups[b]? = some p ∧
      Origin D ω.1 c ((D.derived f).game.run A k w ω).log p ∧ (D.keys ω.1).sk p ≠ fill ∧
      lookup fill c D f k ω w (b+1) A =
        Function.update (lookup fill c D f k ω w b A) p ((D.keys ω.1).sk p) := by
  obtain ⟨p,atp,real⟩ := pivotal fill c D f k ω w A b changed
  have mem := List.mem_eraseDups.mp (List.mem_of_getElem? atp)
  exact ⟨p,atp,source mem,real,(patch fill c D f k ω w A b p atp).2⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
