module

public import Proofs.BeeKEM.Security.CostRepeatScan
public import Proofs.BeeKEM.Security.LiveGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open Live IdealSecret

variable {U : Type} [DecidableEq U] {P : Suite} {n q l : Nat}
    (I : Public.Inputs U P)

def held (k : Nat) (give : U → P.PK → Bool) (s : Option (Public.Group U P)) :
    Request U → Tick Bool
  | .compromise x =>
    let test := every (I.retained s k x) (fun p ↦ ⟨give x p, 1⟩)
    ⟨test.value, test.steps + 3⟩
  | _ => ⟨true, 1⟩

theorem held_value (k : Nat) (give : U → P.PK → Bool) (s : Option (Public.Group U P))
    (r : Request U) : (held I k give s r).value = I.checkHeld k give s r := by
  cases r with
  | compromise x =>
    rw [Bool.eq_iff_iff]
    simp [held, Public.Inputs.checkHeld, Public.Inputs.release]
  | _ => rfl

theorem held_steps (k : Nat) (give : U → P.PK → Bool) {s : Option (Public.Group U P)}
    (seen : Exposed.size s ≤ q) (r : Request U) :
    (held I k give s r).steps ≤ scanBound (q+1) 1 + 3 := by
  cases r with
  | compromise x =>
    have len := (retained_length I s k x).trans (Nat.succ_le_succ seen)
    exact Nat.add_le_add_right (every_steps (f := fun p ↦ ⟨give x p, 1⟩)
      len (fun _ _ ↦ le_refl 1)) 3
  | _ => exact (show 1 ≤ _ from by omega)

def approval (k i : Nat) (pick : Public.Root U P → Bool) (give : U → P.PK → Bool)
    (s : Option (Public.Group U P)) (r : Request U) : Tick Bool :=
  if Public.permits i pick s r then
    let ok := held I k give s r
    ⟨ok.value, ok.steps + 6⟩
  else ⟨false, 6⟩

theorem approval_value (k i : Nat) (pick : Public.Root U P → Bool) (give : U → P.PK → Bool)
    (s : Option (Public.Group U P)) (r : Request U) :
    (approval I k i pick give s r).value = (Public.permits i pick s r && I.checkHeld k give s r) := by
  cases ok : Public.permits i pick s r <;> simp [approval, ok, held_value]

theorem approval_steps (k i : Nat) (pick : Public.Root U P → Bool) (give : U → P.PK → Bool)
    {s : Option (Public.Group U P)} (seen : Exposed.size s ≤ q) (r : Request U) :
    (approval I k i pick give s r).steps ≤ scanBound (q+1) 1 + 9 := by
  rw [approval]
  split
  · exact (Nat.add_le_add_right (held_steps I k give seen r) 6).trans (by omega)
  · exact (show 6 ≤ _ from by omega)

variable (A : Game.Player U (Exposed.AnswerTo U P n)) (k i : Nat) (t : Nat → Bits n) (dummy z : Bits n)
    (other : Exposed.Other U P n i) (pick : Public.Root U P → Bool) (give : U → P.PK → Bool)

def walk (sent : Bool) (s : Public.State U P) :
    Strategy U (Exposed.AnswerTo U P n) → Tick (Option (Transcript U))
  | .stop b => ⟨if sent then some ⟨Public.graph s, [], b, false⟩ else none, 3⟩
  | .ask r next =>
    let ok := approval I k i pick give s.1 r
    if ok.value then
      let a := I.plain k s r
      match Public.move i t dummy z (Public.offTarget i dummy other) sent r a with
      | none => ⟨none, ok.steps + 12⟩
      | some b =>
        let tail := walk b.1 a.state (next b.2)
        ⟨tail.value.map (fun tr ↦ tr.record r a), ok.steps + tail.steps + 20⟩
    else ⟨none, ok.steps + 1⟩

theorem walk_value (sent : Bool) (s : Public.State U P) (a : Strategy U (Exposed.AnswerTo U P n)) :
    (walk I k i t dummy z other pick give sent s a).value =
      I.guardRun k i t dummy z (Public.offTarget i dummy other) pick give sent s a := by
  induction a generalizing sent s with
  | stop => rfl
  | ask r next ih =>
    simp only [walk, Public.Inputs.guardRun, approval_value]
    split
    · cases Public.move i t dummy z (Public.offTarget i dummy other) sent r (I.plain k s r) with
      | none => rfl
      | some b => simp only [ih, Option.bind_some]
    · rfl

def turn (q : Nat) := scanBound (q+1) 1 + 29

theorem walk_steps (sent : Bool) (s : Public.State U P) {a : Strategy U (Exposed.AnswerTo U P n)}
    (bound : a.Within l) (room : Exposed.size s.1 + l ≤ q) :
    (walk I k i t dummy z other pick give sent s a).steps ≤ l * turn q + 3 := by
  induction a generalizing sent s l with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have ok := approval_steps I k i pick give (s := s.1) (q := q) (by omega) r
      have grow := Exposed.plain_size I k s r
      rw [walk, Nat.succ_mul]
      dsimp only
      split
      · split
        · exact (Nat.add_le_add_right ok 12).trans (by unfold turn; omega)
        · rename_i b eq
          have tail := ih b.2 b.1 (I.plain k s r).state (bound b.2) (by omega)
          exact (Nat.add_le_add_right (Nat.add_le_add ok tail) 20).trans (by unfold turn; omega)
      · exact (Nat.add_le_add_right ok 1).trans (by unfold turn; omega)

theorem walk_log (sent : Bool) (s : Public.State U P) {a : Strategy U (Exposed.AnswerTo U P n)}
    (bound : a.Within l) (room : Exposed.size s.1 + l ≤ q)
    {tr : Transcript U} (ok : (walk I k i t dummy z other pick give sent s a).value = some tr) :
    tr.log.length ≤ l ∧ ViewBound tr.log q := by
  induction a generalizing l sent s tr with
  | stop =>
    cases sent <;> simp [walk] at ok
    subst tr
    exact ⟨Nat.zero_le _, by simp [ViewBound]⟩
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      simp only [walk] at ok
      split at ok
      · split at ok
        · contradiction
        · rename_i b _
          obtain ⟨prev, tail, rfl⟩ := Option.map_eq_some_iff.mp ok
          have grow := Exposed.plain_size I k s r
          obtain ⟨len, views⟩ := ih b.2 b.1 _ (bound _) (by omega) tail
          refine ⟨Nat.succ_le_succ len, ?_⟩
          intro x v mem
          rcases List.mem_cons.mp mem with head | rest
          · cases r <;> simp [Request.record] at head
            obtain ⟨rfl, rfl⟩ := head
            exact (Exposed.plain_view I k s _).trans (by omega)
          · exact views _ _ rest
      · contradiction

def program : Tick Bool :=
  let out := walk I k i t dummy z other pick give false (none, ∅) (A (.inl (.ready I.initial)))
  let test := Selected.post k out.value
  ⟨test.value, out.steps + test.steps + 5⟩

theorem program_value :
    (program I A k i t dummy z other pick give).value =
      (Selected.post k (I.guarded k i t dummy z other pick give A)).value := by
  simp only [program, walk_value, Public.Inputs.guarded]

theorem program_iff :
    (program I A k i t dummy z other pick give).value = true ↔
      ∃ tr, I.guarded k i t dummy z other pick give A = some tr ∧ Game.Accept k true tr := by
  rw [program_value]
  cases I.guarded k i t dummy z other pick give A with
  | none => simp [Selected.post]
  | some tr => simp [Selected.post_iff]

def programBound (q : Nat) := q * turn q + 3 + (checkBound q q + 2) + 5

variable {A}

theorem program_steps (queries : Game.QueryBound A q) :
    (program I A k i t dummy z other pick give).steps ≤ programBound q := by
  have first := walk_steps I k i t dummy z other pick give false (none, ∅)
    (queries (.inl (.ready I.initial))) (q := q) (Nat.zero_add q).le
  have ok (tr : Transcript U) := walk_log I k i t dummy z other pick give false (none, ∅)
    (queries (.inl (.ready I.initial))) (q := q) (Nat.zero_add q).le (tr := tr)
  exact Nat.add_le_add_right (Nat.add_le_add first (Selected.post_steps ok)) 5

theorem program_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ programBound (q z)) :=
  let cost := (scan_poly (hq.add (PolyBound.const 1)) (PolyBound.const 1)).add
    (PolyBound.const 29)
  (((hq.mul cost).add (PolyBound.const 3)).add
    ((check_poly hq hq).add (PolyBound.const 2))).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
