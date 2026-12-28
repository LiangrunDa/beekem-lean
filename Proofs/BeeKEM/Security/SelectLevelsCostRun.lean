module

public import Proofs.BeeKEM.Security.SelectLevelsCostStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open Cost (Tick ViewBound)
open Cost.Exposed (size AnswerTo plain_size)
open Wide.Meter (Cache)
open Varying.Meter (reply reading)
open Later.Meter (halt record_log)
open IdealSecret

variable {P : Suite} {n m q h l L p : Nat} {T : Type}

theorem guard_ask (test : Nat → Nat → P.PK → Bool) (has : P.PK → Bool) (req : Request (User m))
    (next : AnswerTo (User m) P n → Strategy (User m) (AnswerTo (User m) P n)) :
    Gate.guard test (Screen.guard has (.ask req next)) =
      .ask req fun y ↦ if Gate.pass test req y && Screen.pass has req y
        then Gate.guard test (Screen.guard has (next y)) else .stop false := by
  rw [Screen.guard, Gate.guard]
  congr 1
  funext y
  cases Gate.pass test req y <;> cases Screen.pass has req y <;> rfl

variable (M : Profile m q) (fill : P.SK) (bk : Book P) (side : Draw P m q h) (C : Cache P m q h) (hh : 0 < h)
    (k cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)

def turnBound (q h N : Nat) := stepBound q h N + 26

def walk (s : Public.State (User m) P) :
    Strategy (User m) (AnswerTo (User m) P n) → Tick (Transcript (User m))
  | .stop b => halt s b
  | .ask req next =>
    let a := step M fill bk side C hh k s req
    let r := a.value.1
    let z := if a.value.2 then
        walk r.state (next (reply cut t value req r))
      else halt r.state false
    ⟨z.value.record req r, a.steps + z.steps + 26⟩

theorem walk_value (s : Public.State (User m) P) (a : Strategy (User m) (AnswerTo (User m) P n))
    (j : Nat) (save : Transcript (User m) → T) :
    save (walk M fill bk side C hh k cut t value s a).value =
      ((((input M fill bk side C hh).script k s j save
        (Gate.guard (check M C.book) (Screen.guard (known bk) a))).fill value).eval
        (ReadTree.cut cut t)) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask req next ih =>
    rw [walk, guard_ask, Public.Inputs.script]
    simp only [step_value M fill bk side C hh k cut t value s req, reading]
    split
    · let r := (input M fill bk side C hh).plain k s req
      exact ih (reply cut t value req r) r.state (j + req.cost) (fun x ↦ save (x.record req r))
    · rfl

theorem walk_steps (cap : bk.length ≤ count m q h) (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    (walk M fill bk side C hh k cut t value s a).steps ≤ l * turnBound q h (count m q h) + 3 := by
  induction a generalizing s l with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have one := step_steps M fill bk side C hh k cap s (by omega) req
      have grow := plain_size (input M fill bk side C hh) k s req
      rw [walk, Nat.succ_mul]
      simp only [step_value M fill bk side C hh k cut t value s req]
      split
      · exact (Nat.add_le_add_right (Nat.add_le_add one
          (ih _ _ (query _) (by omega))) 26).trans (by unfold turnBound; omega)
      · exact (Nat.add_le_add_right (Nat.add_le_add_right one 3) 26).trans (by unfold turnBound; omega)

theorem walk_log (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    let tr := (walk M fill bk side C hh k cut t value s a).value
    tr.log.length ≤ l ∧ ViewBound tr.log (q+1) := by
  induction a generalizing s l with
  | stop => simp [walk, halt, ViewBound]
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have grow := plain_size (input M fill bk side C hh) k s req
      simp only [walk, step_value M fill bk side C hh k cut t value s req]
      apply record_log k _ s (by omega)
      split
      · exact ih _ _ (query _) (by omega)
      · simp [halt, ViewBound]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
