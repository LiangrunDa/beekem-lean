module

public import Proofs.BeeKEM.Security.SelectCostActorTrial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open Cost (Tick)
open Cost.Exposed (AnswerTo)
open Wide.Meter (Cache)
open Varying.Meter (reply)
open Later.Meter (halt)
open IdealSecret

abbrev Code (P : Suite) (m n : Nat) (σ : Type) :=
  Actor (User m) (AnswerTo (User m) P n) σ

variable {σ : Type} {P : Suite} {n m q h L p : Nat}
    (A : Code P m n σ) (M : Mask m q) (fill : P.SK) (bk : Book P)
    (C : Cache P m q h) (hh : 0 < h) (k cut : Nat)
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
      let call := step M fill bk C hh k s req
      let r := call.value.1
      let rest := if call.value.2 then
          let next := A.resume a (reply cut t value req r)
          let run := guarded d next.value r.state
          (⟨run.value, next.steps + run.steps⟩ : Tick _)
        else halt r.state false
      ⟨rest.value.record req r, choice.steps + call.steps + rest.steps + 26⟩

theorem guarded_value (d : Nat) (a : σ) (s : Public.State (User m) P) :
    (A.guarded M fill bk C hh k cut t value d a s).value =
      (Meter.walk M fill bk C hh k cut t value s (A.compile d a)).value := by
  induction d generalizing a s with
  | zero => rfl
  | succ d ih =>
    simp only [guarded, compile]
    cases (A.move a).value with
    | inl => rfl
    | inr req =>
      simp only [Meter.walk]
      split
      · simp only [ih]
      · rfl

theorem guarded_steps (price : A.Within (q+1) p) (d e : Nat) (a : σ) (s : Public.State (User m) P)
    (prior : A.Reached e a) (room : e+d ≤ q+1) :
    (A.guarded M fill bk C hh k cut t value d a s).steps ≤
      (Meter.walk M fill bk C hh k cut t value s (A.compile d a)).steps + (2*d+1)*p := by
  induction d generalizing e a s with
  | zero =>
    have move := price.move e a prior room
    simp only [guarded, compile, Meter.walk, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    omega
  | succ d ih =>
    have left : e < q+1 := by omega
    have move := price.move e a prior left.le
    simp only [guarded, compile]
    cases act : (A.move a).value with
    | inl b =>
      simp only [Meter.walk, Nat.add_mul, Nat.one_mul]
      omega
    | inr req =>
      let r := (step M fill bk C hh k s req).value.1
      let y := reply cut t value req r
      have paid := price.resume _ _ _ prior left act y
      have cost := ih (e+1) _ r.state (.after prior act y) (by omega)
      simp only [Meter.walk]
      have add : (2*(d+1)+1)*p = (2*d+1)*p + 2*p := by ring
      rw [add]
      dsimp only [y,r] at paid cost
      split <;> simp only [halt] at * <;> omega

variable {part : Partition m q L} (d : Classifier part) (i : Slot q) (r : Fin L)

def guardPlay : Tick Bool :=
  let hello := A.boot (.inl (.ready (input M fill bk C hh).initial))
  let run := A.guarded M fill bk C hh k cut t value (q+1) hello.value (none, ∅)
  let last := evaluate k d i r run.value
  ⟨last.value, hello.steps + run.steps + last.steps + 5⟩

theorem guardPlay_value :
    (A.guardPlay M fill bk C hh k cut t value d i r).value =
      (play M fill bk C hh k cut t value d i r (A.player (q+1))).value := by
  simp only [guardPlay, guarded_value, play, player]

def surcharge (q p : Nat) := p + (2*(q+1)+1)*p

theorem surcharge_poly {q p : Nat → Nat} (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ surcharge (q z) (p z)) :=
  let one := PolyBound.const 1
  pp.add ((((PolyBound.const 2).mul (pq.add one)).add one).mul pp)

theorem guardPlay_steps (price : A.Within (q+1) p) :
    (A.guardPlay M fill bk C hh k cut t value d i r).steps ≤
      (play M fill bk C hh k cut t value d i r (A.player (q+1))).steps + surcharge q p := by
  let hello := Sum.inl (α := Reply (User m) P) (β := Option (Bits n))
    (.ready (input M fill bk C hh).initial)
  have start := price.boot hello
  have paid := A.guarded_steps M fill bk C hh k cut t value price (q+1) 0 _
    (none, ∅) (.start hello) (Nat.zero_add _).le
  dsimp only [hello] at start paid
  simp only [guardPlay, guarded_value, play, player, surcharge]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
