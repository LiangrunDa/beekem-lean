module

public import Proofs.BeeKEM.Security.Functional
public import Proofs.BeeKEM.Security.Negligible

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U Ω S R : Type} {a : Strategy U R} {q q' : Nat}

def Strategy.Within : Strategy U R → Nat → Prop
  | .stop _, _ => True
  | .ask _ _, 0 => False
  | .ask _ next, q + 1 => ∀ r, (next r).Within q

theorem Strategy.Within.mono (h : a.Within q) (le : q ≤ q') : a.Within q' := by
  induction a generalizing q q' with
  | stop => trivial
  | ask _ next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      cases q' with
      | zero => contradiction
      | succ q' => exact fun r ↦ ih r (h r) (Nat.le_of_succ_le_succ le)

theorem Strategy.Within.execute_length (h : a.Within q) (G : Game U Ω S R)
    (κ : Nat) (ω : Ω) (w : Nat → Bool) (j : Nat) (st : S) :
    (G.execute κ ω w j st a).log.length ≤ q := by
  induction a generalizing j st q with
  | stop => simp [Game.execute]
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [Game.execute, Transcript.record, List.length_cons]
      exact Nat.succ_le_succ (ih _ (h _) _ _)

namespace Game

def QueryBound (A : Player U R) (q : Nat) : Prop := ∀ r, (A r).Within q

namespace QueryBound

variable {A : Player U R}

theorem mono (h : QueryBound A q) (le : q ≤ q') : QueryBound A q' :=
  fun r ↦ (h r).mono le

theorem length (h : QueryBound A q) (G : Game U Ω S R) (κ : Nat) (w : Nat → Bool) (ω : Ω) :
    (G.run A κ w ω).log.length ≤ q :=
  (h (G.init κ ω).2).execute_length G κ ω w 0 (G.init κ ω).1

theorem challenges (h : QueryBound A q) (G : Game U Ω S R) (κ : Nat)
    (w : Nat → Bool) (ω : Ω) : challengeCount (G.run A κ w ω).log ≤ q :=
  List.countP_le_length.trans (h.length G κ w ω)

theorem adds (h : QueryBound A q) (G : Game U Ω S R) (κ : Nat) (w : Nat → Bool) (ω : Ω) :
    addCount (G.run A κ w ω).log ≤ q :=
  List.countP_le_length.trans (h.length G κ w ω)

theorem updates (h : QueryBound A q) (G : Game U Ω S R) (κ : Nat) (w : Nat → Bool) (ω : Ω) :
    (updateIds (G.run A κ w ω).log).length ≤ q :=
  (List.length_filterMap_le _ _).trans (h.length G κ w ω)

theorem budget (h : QueryBound A q) (G : Game U Ω S R) : G.Budget A q q :=
  fun κ _ b ω ↦ ⟨h.challenges G κ (fun _ ↦ b) ω, h.adds G κ (fun _ ↦ b) ω⟩

theorem hybrid (h : QueryBound A q) (G : Game U Ω S R) (κ : Nat) : G.HybridBudget A κ q :=
  h.challenges G κ

theorem within [DecidableEq U] {P : Suite} (h : QueryBound A q)
    {G : Game U Ω S R} {κ : Nat} {w : Nat → Bool} {ω : Ω} {s : Sample U P}
    (adds : RecordsAdds s.net s.seen (G.run A κ w ω).log)
    (updates : ∀ i ∈ s.seen, s.net.isUpdate i = true → IsUpdate (G.run A κ w ω).log i) :
    s.Within q q :=
  within_of_log adds updates (h.updates G κ w ω) (h.adds G κ w ω)

end QueryBound
end Game
end Proofs.BeeKEM.Security
