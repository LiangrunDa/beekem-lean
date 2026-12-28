module

public import Proofs.BeeKEM.Security.LiveGuardApproval

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U T : Type} {P : Suite} {n k i j : Nat}
    {t : Nat → Bits n} {dummy z : Bits n} {out : Root U P → Bits n}
    {s : State U P} {r : Request U} {a : Frame U P}
    {passed : Bool} {b : Bool × Controller.Reply n (Reply U P)}

theorem move_passed (hit : move i t dummy z out true r a = some b) : b.1 = true := by
  unfold move at hit
  split at hit
  · exact (congrArg Prod.fst (Option.some.inj hit)).symm
  · exact (congrArg Prod.fst (Option.some.inj hit)).symm
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte] at hit
    exact (congrArg Prod.fst (Option.some.inj hit)).symm

variable [DecidableEq U]

def Selected (i : Nat) (t : Nat → Bits n) (out : Root U P → Bits n)
    (pick : Root U P → Bool) (passed : Bool) (s : State U P)
    (tree : Program U P n T) : Prop :=
  if passed then Approved i pick s.1 else
    ∃ p, tree.locate i (fun p _ ↦ out p) t = some p ∧ pick p = true

theorem selected_before (pick : Root U P → Bool)
    (go : Controller.Reply n (Reply U P) → Program U P n T)
    (now : ∀ p, a.reply = .inr (some p) → p.op - 1 = i →
      i+1 < boundary a.state.1 ∧ (Approved i pick a.state.1 ↔ pick p = true))
    (hit : move i t dummy z out false r a = some b) :
    (b.1 = true → i+1 < boundary a.state.1) ∧
      (Selected i t out pick false s (reading r j a go) ↔
        Selected i t out pick b.1 a.state (go b.2)) := by
  cases eq : a.reply with
  | inl =>
    rw [move, eq] at hit
    obtain rfl := Option.some.inj hit
    simp [Selected, reading, eq]
  | inr reply =>
    cases reply with
    | none =>
      rw [move, eq] at hit
      obtain rfl := Option.some.inj hit
      simp [Selected, reading, eq]
    | some p =>
      rw [reading_some _ _ _ _ eq]
      by_cases target : p.op - 1 = i
      · have current := now p eq target
        by_cases cost : r.cost = 1
        · simp only [move, eq, target, true_and, ↓reduceIte, ite_eq_left cost,
            Option.some.injEq] at hit
          subst b
          simp [cost, Selected, Program.locate, target, current.2, current.1]
        · simp [move, eq, target, cost] at hit
      · simp only [move, eq, target, false_and, ↓reduceIte, Option.some.injEq] at hit
        subst b
        by_cases cost : r.cost = 1 <;>
          simp [cost, Selected, Program.locate, target, omitRoot]

theorem read_passed {x : U} {c : Nat} {p : Root U P} (pick : Root U P → Bool)
    (got : read s x c = some p) (atOp : p.op = i+1) :
    i+1 < boundary s.1 ∧ (Approved i pick s.1 ↔ pick p = true) := by
  refine ⟨?_, approved_read pick got atOp⟩
  obtain ⟨_, _, g, here, _, seen, _⟩ := address got
  rw [here, ← atOp]
  exact lt_nextId seen

namespace Inputs

variable {I : Inputs U P}

theorem plain_passed (pick : Root U P → Bool) (hist : Covered s.1 (fun p ↦ 0 < p.op))
    (p : Root U P) (eq : (I.plain k s r).reply = .inr (some p)) (pos : p.op - 1 = i) :
    i+1 < boundary (I.plain k s r).state.1 ∧
      (Approved i pick (I.plain k s r).state.1 ↔ pick p = true) := by
  have gt : 0 < p.op := I.read_covered k hist eq
  have op : p.op = i+1 := by omega
  cases r with
  | challenge x c | reveal x c =>
    exact read_passed (s := s) (x := x) (c := c) pick (Sum.inr.inj eq) op
  | _ => contradiction

theorem selected_step (pick : Root U P → Bool)
    (go : Controller.Reply n (Reply U P) → Program U P n T)
    (hist : Covered s.1 (fun p ↦ 0 < p.op))
    (later : passed = true → i+1 < boundary s.1)
    (hit : move i t dummy z out passed r (I.plain k s r) = some b) :
    (b.1 = true → i+1 < boundary (I.plain k s r).state.1) ∧
      (Selected i t out pick passed s (reading r j (I.plain k s r) go) ↔
        Selected i t out pick b.1 (I.plain k s r).state (go b.2)) := by
  cases passed with
  | false => exact selected_before pick go (plain_passed pick hist) hit
  | true =>
    have next := move_passed hit
    refine ⟨fun _ ↦ (later rfl).trans_le (I.plain_mono k s r), ?_⟩
    simp only [Selected, next, ↓reduceIte, I.plain_approved, permits_later pick r (later rfl),
      and_true]

end Inputs
end Proofs.BeeKEM.Security.Live.Public
