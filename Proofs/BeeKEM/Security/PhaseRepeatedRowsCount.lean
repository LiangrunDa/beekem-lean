module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsDecode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {l : Nat}

def word (v : Fin d → Bool) (guess : Bool) (j : Nat) :=
  if hj : j < d then v ⟨j,hj⟩ else guess

theorem word_at (v : Fin d → Bool) (guess : Bool) : word v guess d = guess :=
  dite_eq_right (Nat.lt_irrefl _)

def description (m q l r d : Nat) (v : Fin d → Bool) : Mask m q :=
  Relay.mask m (bit l (schedule r d (word v true)))

theorem description_injective (m : Nat) (limit : Cycles.budget l (chain r d) ≤ q+1) :
    Function.Injective (description m q l r d) := by
  intro v w eq
  have rows := congrArg Mask.row eq
  have times := bit_injective (funded limit (word v true)) (funded limit (word w true)) rows
  have same := (schedule_iff _ _ _ _).mp times
  funext i
  simpa only [word,dite_eq_left i.isLt] using same i.val i.isLt

theorem description_card (m : Nat) (limit : Cycles.budget l (chain r d) ≤ q+1) :
    (Set.range (description m q l r d)).ncard = 2^d := by
  rw [Set.ncard_range_of_injective (description_injective m limit)]
  simp

def received (q : Nat) (l : Nat) (t : Transcript (User m)) :=
  (program m q (l+5)).plan.selected 0 t

theorem received_eq {t : Transcript (User m)}
    (log : t.log = history a b xs s rs) :
    received q xs.length t = Relay.mask m (bit xs.length rs) := by
  have eq : (program m q (xs.length+5)).plan.decisions 0 t = bit xs.length rs := by
    funext i
    apply Bool.eq_iff_iff.mpr
    change choose (xs.length+5) i (beforeRow i t.log) = true ↔ _
    rw [log,exact_selection,bit_iff]
  rw [received,RowPlan.selected,eq]
  rfl

theorem recorded {t : Transcript (User m)} (ok : Record a b xs k rs t)
    (limit : xs.length+6+elapsed rs ≤ q+2)
    (budget : Cycles.budget xs.length (chain r d) ≤ q+1) (v : Fin d → Bool) (guess : Bool) :
    received q xs.length t = description m q xs.length r d v ∧ t.guess = guess ↔
      Path a b xs k r d (word v guess) t := by
  obtain ⟨s,eq,_⟩ := ok.exactLog
  have same : schedule r d (word v true) = schedule r d (word v guess) := by
    apply (schedule_iff _ _ _ _).mpr
    exact fun j lt ↦ by simp only [word, dite_eq_left lt]
  rw [received_eq eq,description,same,Path,word_at]
  refine and_congr_left' ?_
  constructor
  · intro equal
    have values := bit_injective limit (funded budget _) (congrArg Mask.row equal)
    exact values ▸ ok
  · intro witness
    rw [ok.unique witness]

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
