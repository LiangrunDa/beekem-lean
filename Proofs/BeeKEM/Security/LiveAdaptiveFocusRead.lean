module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusPositions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} {use : U → Nat → Prop} {i : Nat} {rs : List (Request U)}
    {x y : List (Response U P n)} {guess : Round.Judge U P n}

theorem same_play (agree : ∀ more, guess (x ++ more) = guess (y ++ more)) :
    perform (fun h ↦ .stop (guess h)) rs x = perform (fun h ↦ .stop (guess h)) rs y := by
  induction rs generalizing x y with
  | nil =>
    have eq : guess x = guess y := by simpa only [List.append_nil] using agree []
    exact congrArg Strategy.stop eq
  | cons r rs ih =>
    refine congrArg (Strategy.ask r) (funext fun z ↦ ih (x := x ++ [z]) (y := y ++ [z]) ?_)
    intro more
    rw [List.append_assoc, List.append_assoc]
    exact agree _

def inspect (i : Nat) (decide : Bits n → Bool) (hs : List (Response U P n)) : Bool :=
  ((hs[i]?).bind readResult).any decide

theorem unaffected {V : Type} {ys : List V} (j : Nat) (outside : ys.length ≠ j)
    (z w : V) (tail : List V) : ((ys ++ [z]) ++ tail)[j]? = ((ys ++ [w]) ++ tail)[j]? := by
  rw [List.append_assoc, List.append_assoc]
  by_cases before : j < ys.length
  · rw [List.getElem?_append_left before, List.getElem?_append_left before]
  have after : ys.length ≤ j := by omega
  rw [List.getElem?_append_right after, List.getElem?_append_right after]
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show j - ys.length ≠ 0 by omega)
  rw [hd]
  rfl

theorem reads_at (vote : Bits n → Bool)
    (perm : ∀ (j : Nat), x.length + j = i → ∀ u c, rs[j]? = some (.challenge u c) → use u c) :
    Public.ReadsOnly use (perform (fun h ↦ .stop (inspect i vote h)) rs x) := by
  induction rs generalizing x with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_, fun z ↦ ih (x := x ++ [z]) ?_⟩
    · intro u c eq unused z w
      have outside : x.length ≠ i := fun same ↦ unused (perm 0 same u c (congrArg some eq))
      apply same_play
      intro more
      simp only [inspect, unaffected i outside (.inr (some z)) (.inr (some w)) more]
    · intro j eq u c hit
      apply perm (j+1) _ u c hit
      simp only [List.length_append, List.length_singleton] at eq
      omega

theorem reads_spot {j : Nat} {u : U} {c : Nat}
    (slot : rs[j]? = some (.challenge u c)) (ok : use u c) (vote : Bits n → Bool) :
    Public.Reads use (Growing.play (P := P) rs (inspect (j+1) vote)) := by
  intro hello
  apply reads_at
  intro l eq y d hit
  have same : j = l := by simpa only [List.length_singleton, Nat.add_comm 1, Nat.add_right_cancel_iff]
    using eq.symm
  rw [← same, slot] at hit
  cases hit
  exact ok

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
