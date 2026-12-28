module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

variable [DecidableEq A]

inductive Updates (p : X → Instruction A V X) :
    List X → (A → V) → (A → V) → List (List A) → Prop where
  | nil (m : A → V) : Updates p [] m m []
  | cons {x xs m o n edits} (first : Run p (p x) m o)
      (later : Updates p xs o.memory n edits) :
      Updates p (x :: xs) m n (o.writes :: edits)

namespace Updates

variable {p : X → Instruction A V X} {xs : List X} {m n : A → V}
    {edits : List (List A)}

def touched (edits : List (List A)) := edits.flatten.toFinset

theorem length (h : Updates p xs m n edits) : edits.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem touched_cons (writes : List A) (edits : List (List A)) :
    touched (writes :: edits) = writes.toFinset ∪ touched edits := by
  ext a
  simp [touched]

theorem old (h : Updates p xs m n edits) (a : A)
    (fresh : a ∉ touched edits) : n a = m a := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    simp only [touched_cons,Finset.mem_union,List.mem_toFinset,not_or] at fresh
    exact (ih fresh.2).trans (first.old a fresh.1)

theorem per (h : Updates p xs m n edits)
    (limit : ∀ ws ∈ edits, ws.toFinset.card ≤ c) :
    (touched edits).card ≤ xs.length * c := by
  induction h with
  | nil => simp [touched]
  | @cons x xs m o n edits first later ih =>
    have one := limit _ (List.mem_cons_self ..)
    have rest := ih (fun w hw ↦ limit w (List.mem_cons_of_mem _ hw))
    rw [touched_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add one rest)

theorem count (h : Updates p xs m n edits)
    (limit : ∀ ws ∈ edits, ws.length ≤ c) :
    (touched edits).card ≤ xs.length * c :=
  h.per fun ws hw ↦ (List.toFinset_card_le ..).trans (limit ws hw)

theorem total (edits : List (List A)) (limit : edits.flatten.length ≤ s) :
    (touched edits).card ≤ s :=
  (List.toFinset_card_le ..).trans limit

end Updates

end BeeKEMVariants.Dynamic.Probe
