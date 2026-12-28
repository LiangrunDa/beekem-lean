module

public import Proofs.BeeKEM.Security.CostPath
public import Proofs.BeeKEM.Security.LiveAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat

open Live IdealSecret Exposed

variable {U T : Type} {P : Suite} {n q : Nat}

def author (a : Public.Frame U P) : Option U :=
  match a.reply with
  | .inl _ => none
  | .inr p => p.map Public.Root.author

theorem reading_author (i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (r : Request U) (j : Nat) (a : Public.Frame U P)
    (go : AnswerTo U P n → Public.Program U P n T) :
    ((Public.reading r j a go).locate i other t).map Public.Root.author =
      match Exposed.advance i t other z false r a with
      | none => none
      | some sy =>
        if sy.1 then author a else ((go sy.2).locate i other t).map Public.Root.author := by
  cases he : a.reply with
  | inl y => simp [Public.reading, Exposed.advance, he]
  | inr value =>
    cases value with
    | none => simp [Public.reading, Exposed.advance, he]
    | some p =>
      by_cases hit : p.op - 1 = i <;> cases r <;>
        simp [Public.reading, Exposed.advance, he, Public.Program.locate, Exposed.access,
          Public.offTarget, author, hit]

variable [DecidableEq U] (I : Public.Inputs U P)

def walk (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) :
    Strategy U (AnswerTo U P n) → Tick (Option U × Option (Transcript U))
  | .stop b =>
    ⟨(none, if sent then some ⟨Public.graph s, [], b, false⟩ else none), 4⟩
  | .ask r next =>
    let a := I.plain k s r
    match Exposed.advance i t other z sent r a with
    | none => ⟨(none, none), 13⟩
    | some sy =>
      let tail := walk k i t other z sy.1 a.state (next sy.2)
      let tag := if sent then none else if sy.1 then author a else tail.value.1
      ⟨(tag, tail.value.2.map (fun tr ↦ tr.record r a)), tail.steps + 22⟩

theorem walk_result (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) (a : Strategy U (AnswerTo U P n)) :
    (walk I k i t other z sent s a).value.2 =
      (Exposed.replay I k i t other z sent s a).value := by
  induction a generalizing sent s with
  | stop => rfl
  | ask r next ih =>
    simp only [walk, Exposed.replay]
    cases Exposed.advance i t other z sent r (I.plain k s r) with
    | none => rfl
    | some sy => simp only [ih]

theorem walk_author (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (s : Public.State U P) (a : Strategy U (AnswerTo U P n))
    (j : Nat) (save : Transcript U → T) :
    (walk I k i t other z false s a).value.1 =
      ((I.script k s j save a).locate i other t).map Public.Root.author := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    simp only [walk, Public.Inputs.script, reading_author i t other z]
    cases Exposed.advance i t other z false r (I.plain k s r) with
    | none => rfl
    | some sy =>
      obtain ⟨d, y⟩ := sy
      cases d with
      | true => rfl
      | false => exact ih y _ _ _

theorem walk_steps (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) {a : Strategy U (AnswerTo U P n)}
    (bound : a.Within q) : (walk I k i t other z sent s a).steps ≤ 22 * q + 4 := by
  induction a generalizing q sent s with
  | stop => exact Nat.add_le_add_right (Nat.zero_le (22 * q)) 4
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [walk]
      split
      · exact (show 13 ≤ 22 * (q + 1) + 4 from by omega)
      · exact (Nat.add_le_add_right (ih _ _ _ (bound _)) 22).trans (by omega)

variable {l : Nat} (A : Game.Player U (AnswerTo U P n))

def dispatch (k i : Nat) (u : U) (t : Position.Prefix (Bits n) l)
    (other : Other U P n i) (z : Bits n) : Tick Bool :=
  let out := walk I k i (Selected.internal t) other z false (none, ∅)
    (A (.inl (.ready I.initial)))
  let test := Selected.post k out.value.2
  ⟨if out.value.1 = some u then test.value else false, out.steps + test.steps + 7⟩

theorem dispatch_value (k i : Nat) (u : U) (t : Position.Prefix (Bits n) l)
    (other : Other U P n i) (z pad : Bits n) (lt : i < l) :
    (dispatch I A k i u t other z).value =
      if ((I.tree A k).locate i other (Position.extend t pad)).map Public.Root.author = some u
      then (Exposed.program I A k i t other z).value else false := by
  have e := walk_author I k i (Selected.internal t) other z (none, ∅)
    (A (.inl (.ready I.initial))) 0 id
  have tag := e.trans (congrArg (Option.map Public.Root.author)
    ((I.tree A k).locate_prefix other (Selected.internal_prefix t pad lt)))
  simp only [dispatch, tag, walk_result, Exposed.program, ite_eq_left lt, Exposed.run]

def dispatchBound (q : Nat) := 22 * q + 4 + (checkBound q q + 2) + 7

variable {A}

theorem dispatch_steps (queries : Game.QueryBound A q) (k i : Nat) (u : U)
    (t : Position.Prefix (Bits n) l) (other : Other U P n i) (z : Bits n) :
    (dispatch I A k i u t other z).steps ≤ dispatchBound q := by
  have first := walk_steps I k i (Selected.internal t) other z false (none, ∅)
    (queries (.inl (.ready I.initial)))
  have complete (tr : Transcript U) := replay_log I k i (Selected.internal t) other z false
    (none, ∅) (queries (.inl (.ready I.initial))) (q := q) (Nat.zero_add q).le (tr := tr)
  simp only [dispatch, walk_result]
  exact Nat.add_le_add_right (Nat.add_le_add first (Selected.post_steps complete)) 7

theorem dispatch_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ dispatchBound (q z)) :=
  ((((PolyBound.const 22).mul hq).add (PolyBound.const 4)).add
    ((check_poly hq hq).add (PolyBound.const 2))).add (PolyBound.const 7)

end Proofs.BeeKEM.Security.Cost.Repeat
