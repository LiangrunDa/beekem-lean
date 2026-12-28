module

public import Proofs.BeeKEM.Security.LiveGuardStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public.Inputs

open IdealSecret

variable {U T : Type} [DecidableEq U] {P : Suite} {n : Nat}

private theorem accepted_iff {X : Type} (c : Prop) [Decidable c] (x : Option X) (y : X) :
    (if c then x else none) = some y ↔ c ∧ x = some y := by
  split <;> simp_all

variable (I : Inputs U P) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)

theorem guardRun_iff (out : Root U P → Bits n) (pick : Root U P → Bool)
    (give : U → P.PK → Bool) (passed : Bool) (s : State U P)
    (a : Strategy U (Controller.Reply n (Reply U P)))
    (hist : Covered s.1 (fun p ↦ 0 < p.op)) (later : passed = true → i+1 < boundary s.1)
    (j : Nat) (save : Transcript U → T) (tr : Transcript U) :
    Approved i pick s.1 ∧ I.guardRun k i t dummy z out pick give passed s a = some tr ↔
      I.execute k i t dummy z out passed s a = some tr ∧
      Selected i t out pick passed s (I.script k s j save a) ∧
      Given (P := P) give (I.releases k i t dummy z out passed s a) := by
  induction a generalizing s passed j save tr with
  | stop =>
    cases passed <;> simp [guardRun, execute, Selected, releases, and_comm]
  | ask r next ih =>
    let ans := I.plain k s r
    let keep := fun tr ↦ save (Transcript.record tr r ans)
    let go := fun y ↦ I.script k ans.state (j+r.cost) keep (next y)
    rw [guardRun, execute, script, releases]
    dsimp only
    cases hit : move i t dummy z out passed r (I.plain k s r) with
    | none => simp
    | some b =>
      have step := selected_step (j := j) pick go hist later hit
      have prior := I.plain_approved k i pick s r
      have recur := ih b.2 b.1 ans.state (I.plain_positive k s r hist) step.1 (j + r.cost) keep
      simp only [accepted_iff, Bool.and_eq_true, Option.bind_some, Option.map_eq_some_iff,
        checkHeld_iff, given_append]
      constructor
      · rintro ⟨old, ⟨allow, valid⟩, tr', run, result⟩
        obtain ⟨orig, selected, held⟩ := (recur tr').mp ⟨prior.mpr ⟨old, allow⟩, run⟩
        exact ⟨⟨tr', orig, result⟩, step.2.mpr selected, valid, held⟩
      · rintro ⟨⟨tr', orig, result⟩, selected, valid, held⟩
        obtain ⟨appr, run⟩ := (recur tr').mpr ⟨orig, step.2.mp selected, held⟩
        obtain ⟨old, allow⟩ := prior.mp appr
        exact ⟨old, ⟨allow, valid⟩, tr', run, result⟩

theorem guarded_iff (other : ∀ p : Root U P, p.op - 1 ≠ i → Bits n)
    (pick : Root U P → Bool) (give : U → P.PK → Bool)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (tr : Transcript U) :
    I.guarded k i t dummy z other pick give A = some tr ↔
      I.select k i t dummy z other A = some tr ∧
      (∃ p, (I.tree A k).locate i other t = some p ∧ pick p = true) ∧
      Given (P := P) give (I.wallets k i t dummy z (offTarget i dummy other) A) := by
  let out := offTarget i dummy other
  have test := I.guardRun_iff k i t dummy z out pick give false (none, ∅)
    (A (.inl (.ready I.initial))) (covered_none _) (by simp) 0 id tr
  have ok : Approved i pick (none : Option (Group U P)) := covered_none _
  have eq : (fun p (_ : p.op - 1 ≠ i) ↦ out p) = other := by
    funext p ne
    exact dite_eq_right ne
  rw [and_iff_right ok, Selected, ite_eq_right (by decide : ¬ false = true), eq] at test
  exact test

theorem guarded_eq_none (other : ∀ p : Root U P, p.op - 1 ≠ i → Bits n)
    (pick : Root U P → Bool) (give : U → P.PK → Bool)
    (A : Game.Player U (Controller.Reply n (Reply U P)))
    (no : I.select k i t dummy z other A = none) :
    I.guarded k i t dummy z other pick give A = none := by
  cases got : I.guarded k i t dummy z other pick give A with
  | none => rfl
  | some tr =>
    have eq := ((I.guarded_iff k i t dummy z other pick give A tr).mp got).1
    rw [no] at eq
    contradiction

end Proofs.BeeKEM.Security.Live.Public.Inputs
