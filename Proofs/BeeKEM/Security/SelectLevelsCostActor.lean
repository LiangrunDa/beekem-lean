module

public import Proofs.BeeKEM.Security.SelectLevelsCostRun
public import Proofs.BeeKEM.Security.CommonCostComponent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open Cost (Tick)
open Cost.Exposed (AnswerTo)
open Wide.Meter (Cache)
open Varying.Meter (reply)
open Later.Meter (halt)
open IdealSecret

open Select.Meter.Actor (Code final compile surcharge surcharge_poly)
open Select.Common.Compile (Checker)

variable {σ : Type} {P : Suite} {n m q h p : Nat}
    (A : Code P m n σ) (M : Profile m q) (fill : P.SK) (bk : Book P)
    (side : Draw P m q h) (C : Cache P m q h) (hh : 0 < h) (k cut : Nat)
    (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)

def guarded : Nat → σ → Public.State (User m) P → Tick (Transcript (User m))
  | 0, a, s =>
    let choice := A.move a
    let stop := halt s (final choice.value)
    ⟨stop.value, choice.steps + stop.steps⟩
  | d+1, a, s =>
    let choice := A.move a
    match choice.value with
    | .inl b =>
      let stop := halt s b
      ⟨stop.value, choice.steps + stop.steps⟩
    | .inr req =>
      let call := step M fill bk side C hh k s req
      let r := call.value.1
      let rest := if call.value.2 then
          let next := A.resume a (reply cut t value req r)
          let run := guarded d next.value r.state
          (⟨run.value, next.steps + run.steps⟩ : Tick _)
        else halt r.state false
      ⟨rest.value.record req r, choice.steps + call.steps + rest.steps + 26⟩

theorem guarded_value (d : Nat) (a : σ) (s : Public.State (User m) P) :
    (guarded A M fill bk side C hh k cut t value d a s).value =
      (walk M fill bk side C hh k cut t value s (A.compile d a)).value := by
  induction d generalizing a s with
  | zero => rfl
  | succ d ih =>
    simp only [guarded, compile]
    cases (A.move a).value with
    | inl => rfl
    | inr req =>
      simp only [walk]
      split
      · simp only [ih]
      · rfl

theorem guarded_steps (price : A.Within (q+1) p) (d e : Nat) (a : σ) (s : Public.State (User m) P)
    (prior : A.Reached e a) (room : e+d ≤ q+1) :
    (guarded A M fill bk side C hh k cut t value d a s).steps ≤
      (walk M fill bk side C hh k cut t value s (A.compile d a)).steps + (2*d+1)*p := by
  induction d generalizing e a s with
  | zero =>
    have move := price.move e a prior room
    simp only [guarded, compile, walk, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    omega
  | succ d ih =>
    have left : e < q+1 := by omega
    have move := price.move e a prior left.le
    simp only [guarded, compile]
    cases act : (A.move a).value with
    | inl b =>
      simp only [walk, Nat.add_mul, Nat.one_mul]
      omega
    | inr req =>
      let r := (step M fill bk side C hh k s req).value.1
      let y := reply cut t value req r
      have paid := price.resume _ _ _ prior left act y
      have cost := ih (e+1) _ r.state (.after prior act y) (by omega)
      simp only [walk]
      have add : (2*(d+1)+1)*p = (2*d+1)*p + 2*p := by ring
      rw [add]
      dsimp only [y,r] at paid cost
      split <;> simp only [halt] at * <;> omega

section Scoring

variable {test : Transcript (User m) → Bool} {u : Nat} (d : Checker test)
    (M : Profile m q) (fill : P.SK) (bk : Book P) (side : Draw P m q h) (C : Cache P m q h)
    (hh : 0 < h) (k j : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)
    (A : Code P m n σ)

def play : Tick Bool :=
  let hello := A.boot (.inl (.ready (input M fill bk side C hh).initial))
  let run := guarded A M fill bk side C hh k j t value (q+1) hello.value (none, ∅)
  let last := d.run run.value
  ⟨last.value, hello.steps + run.steps + last.steps + 5⟩

theorem play_value :
    (play d M fill bk side C hh k j t value A).value =
      test ((((input M fill bk side C hh).tree (Gate.player (check M C.book) (Screen.player (known bk) (A.player (q+1)))) k).fill value).eval
        (ReadTree.cut j t)) := by
  have eq := walk_value M fill bk side C hh k j t value (none, ∅)
    (A.player (q+1) (.inl (.ready (input M fill bk side C hh).initial))) 0 id
  simp only [play, Checker.correct, guarded_value]
  exact congrArg test eq

def bound (q h N p u : Nat) := (q+1) * turnBound q h N + 3 + surcharge q u + p + 5

theorem play_steps (cap : bk.length ≤ count m q h) (limit : d.Within q p)
    (price : A.Within (q+1) u) :
    (play d M fill bk side C hh k j t value A).steps ≤ bound q h (count m q h) p u := by
  let hello := Sum.inl (α := Reply (User m) P) (β := Option (Bits n))
    (.ready (input M fill bk side C hh).initial)
  have start := price.boot hello
  have paid := guarded_steps A M fill bk side C hh k j t value price (q+1) 0 _
    (none, ∅) (.start hello) (Nat.zero_add _).le
  have query := A.compile_within (q+1) (A.boot hello).value
  have steps := walk_steps M fill bk side C hh k j t value cap (none, ∅) query (Nat.zero_add _).le
  have log := walk_log M fill bk side C hh k j t value (none, ∅) query (Nat.zero_add _).le
  have last := limit _ log.1 log.2
  dsimp only [hello] at start paid steps last
  simp only [play, guarded_value, bound, surcharge]
  omega

theorem bound_poly {q h N p u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z) (p z) (u z)) :=
  let each := (step_poly pq ph pn).add (PolyBound.const 26)
  let loop := ((pq.add (PolyBound.const 1)).mul each).add (PolyBound.const 3)
  ((loop.add (surcharge_poly pq pu)).add pp).add (PolyBound.const 5)

end Scoring

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
