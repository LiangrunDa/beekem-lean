module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineLayout

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

namespace Updates

variable [DecidableEq A] {p : X → Instruction A V X} {m n u : A → V}
    {xs ys : List X} {first second : List (List A)}

theorem append (h : Updates p xs m n first) (g : Updates p ys n u second) :
    Updates p (xs ++ ys) m u (first ++ second) := by
  induction h with
  | nil => exact g
  | cons step _ ih => exact .cons step (ih g)

theorem stream (entry : Fin d → X) (valid : ℕ → (A → V) → Prop) (start : valid 0 m)
    (next : ∀ i : Fin d, ∀ store, valid i.val store →
      ∃ o, Run p (p (entry i)) store o ∧ o.writes.toFinset.card ≤ c ∧ valid (i.val+1) o.memory)
    (n : ℕ) (le : n ≤ d) :
    ∃ store edits, Updates p ((List.ofFn entry).take n) m store edits ∧
      (∀ w ∈ edits, w.toFinset.card ≤ c) ∧ valid n store := by
  induction n with
  | zero => exact ⟨m,[],.nil _,by simp,start⟩
  | succ n ih =>
    obtain ⟨store,edits,h,limit,ok⟩ := ih (Nat.le_of_succ_le le)
    let i : Fin d := ⟨n,le⟩
    obtain ⟨o,step,cost,closed⟩ := next i store ok
    have split : (List.ofFn entry).take (n+1) =
        (List.ofFn entry).take n ++ [entry i] := by
      rw [List.take_succ_eq_append_getElem (by simpa using (show n < d from le)),List.getElem_ofFn]
    rw [split]
    refine ⟨o.memory,edits ++ [o.writes],h.append (.cons step (.nil _)),?_,closed⟩
    intro w hw
    rcases List.mem_append.mp hw with hit | hit
    · exact limit w hit
    simpa only [List.mem_singleton.mp hit] using (show o.writes.toFinset.card ≤ c from cost)

theorem loaded (entry : Fin d → X) (valid : ℕ → (A → V) → Prop) (start : valid 0 m)
    (next : ∀ i : Fin d, ∀ store, valid i.val store →
      ∃ o, Run p (p (entry i)) store o ∧ o.writes.toFinset.card ≤ c ∧ valid (i.val+1) o.memory) :
    ∃ store edits, Updates p (List.ofFn entry) m store edits ∧
      (∀ w ∈ edits, w.toFinset.card ≤ c) ∧ valid d store := by
  simpa only [List.take_of_length_le (show (List.ofFn entry).length ≤ d by simp)]
    using stream entry valid start next d le_rfl

end Updates

end BeeKEMVariants.Dynamic.Probe
