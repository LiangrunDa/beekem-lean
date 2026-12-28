module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedProbe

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

def Held (D : Data U Ω P n) (seed : Ω) (k : Nat) (qs : List (Query U))
    (x : U) (s : View) (p : P.PK) :=
  (Scan.later qs s x (Scan.lastAdd qs s x) < k ∧ p = D.initial seed x) ∨
    ∃ i ∈ s, Query.update x i ∈ qs ∧ Scan.issuedAfter qs s x i < k ∧
      p = (D.tape seed x i).key 0

theorem reported
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (req : v.request = .compromise x) :
    p ∈ FirstKey.offered v.request v.answer.reply ↔
      Held D ω.1 k ((D.derived f).game.run A k w ω).log x (v.before.1.1.inbox x) p := by
  have present : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  unfold journal at present
  dsimp only at present
  have log := Roster.aligned_derived D k ω w A f
  have cap := capture part x
  rw [frame_eq present,req]
  change p ∈ (D.snapshot v.before.1.1 k x).held.map Prod.fst ↔ _
  rw [held_iff cap]
  constructor
  · rintro ⟨_|i,kept,eq⟩
    · exact .inl ⟨(log.initial cap.subset cap.closed).mp kept,eq⟩
    obtain ⟨has,up,small⟩ := (log.rotation cap.subset).mp kept
    exact .inr ⟨i,has,up,small,eq⟩
  rintro (⟨small,eq⟩|⟨i,has,up,small,eq⟩)
  · exact ⟨none,(log.initial cap.subset cap.closed).mpr small,eq⟩
  exact ⟨some i,(log.rotation cap.subset).mpr ⟨has,up,small⟩,eq⟩

theorem offered_iff
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail) :
    p ∈ FirstKey.offered v.request v.answer.reply ↔
      ∃ x s, v.log = .compromise x s ∧ Held D ω.1 k ((D.derived f).game.run A k w ω).log x s p := by
  have present : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  unfold journal at present
  dsimp only at present
  have recorded {x : U} (req : v.request = .compromise x) :
      v.log = .compromise x (v.before.1.1.inbox x) := by
    rw [Frame.log,frame_eq present,req]
    rfl
  constructor
  · intro mem
    obtain ⟨x,req⟩ := who mem
    exact ⟨x,_,recorded req,(reported part req).mp mem⟩
  rintro ⟨x,s,eq,ok⟩
  have req : v.request = .compromise x := by
    rw [Frame.log] at eq
    cases h : v.request <;> simp [h,Request.record] at eq
    exact congrArg _ eq.1
  obtain rfl := (Query.compromise.inj ((recorded req).symm.trans eq)).2
  exact (reported part req).mpr ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
