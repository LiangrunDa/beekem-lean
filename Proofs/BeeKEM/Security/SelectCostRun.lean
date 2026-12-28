module

public import Proofs.BeeKEM.Security.SelectCostStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick ViewBound)
open Cost.Exposed (size AnswerTo plain_size)
open Wide.Meter (Cache)
open Varying.Meter (reply reading)
open Later.Meter (halt record_log marker marker_value marker_steps markBound)
open IdealSecret

variable {P : Suite} {n m q h l L p : Nat} {T : Type}

structure Classifier (part : Partition m q L) where
  run : Slot q → Transcript (User m) → Tick (Fin L)
  correct : ∀ i tr, (run i tr).value = part i tr

def Classifier.Within {part : Partition m q L} (d : Classifier part) (p : Nat) :=
  ∀ i tr, tr.log.length ≤ q+1 → ViewBound tr.log (q+1) → (d.run i tr).steps ≤ p

def single (choose : Slot q → Mask m q) (active : ∀ i, (choose i).row i = true) :
    Classifier (Plan.single choose active).part where
  run _ _ := ⟨0, 1⟩
  correct _ _ := rfl

theorem single_within (choose : Slot q → Mask m q) (active : ∀ i, (choose i).row i = true) :
    (single choose active).Within 1 := fun _ _ _ _ ↦ le_rfl

theorem guard_ask (test : Nat → P.PK → Bool) (has : P.PK → Bool) (req : Request (User m))
    (next : AnswerTo (User m) P n → Strategy (User m) (AnswerTo (User m) P n)) :
    Gate.guard test (Screen.guard has (.ask req next)) =
      .ask req fun y ↦ if Gate.pass test req y && Screen.pass has req y
        then Gate.guard test (Screen.guard has (next y)) else .stop false := by
  rw [Screen.guard, Gate.guard]
  congr 1
  funext y
  cases Gate.pass test req y <;> cases Screen.pass has req y <;> rfl

variable (M : Mask m q) (fill : P.SK) (bk : Book P) (C : Cache P m q h) (hh : 0 < h)
    (k cut : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)

def turnBound (q h N : Nat) := stepBound q h N + 26

def walk (s : Public.State (User m) P) :
    Strategy (User m) (AnswerTo (User m) P n) → Tick (Transcript (User m))
  | .stop b => halt s b
  | .ask req next =>
    let a := step M fill bk C hh k s req
    let r := a.value.1
    let z := if a.value.2 then
        walk r.state (next (reply cut t value req r))
      else halt r.state false
    ⟨z.value.record req r, a.steps + z.steps + 26⟩

theorem walk_value (s : Public.State (User m) P) (a : Strategy (User m) (AnswerTo (User m) P n))
    (j : Nat) (save : Transcript (User m) → T) :
    save (walk M fill bk C hh k cut t value s a).value =
      ((((input M fill bk C hh).script k s j save
        (Gate.guard (check M C.book) (Screen.guard (known bk) a))).fill value).eval
        (ReadTree.cut cut t)) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask req next ih =>
    rw [walk, guard_ask, Public.Inputs.script]
    simp only [step_value M fill bk C hh k cut t value s req, reading]
    split
    · let r := (input M fill bk C hh).plain k s req
      exact ih (reply cut t value req r) r.state (j + req.cost) (fun x ↦ save (x.record req r))
    · rfl

theorem walk_steps (cap : bk.length ≤ count m q h) (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    (walk M fill bk C hh k cut t value s a).steps ≤ l * turnBound q h (count m q h) + 3 := by
  induction a generalizing s l with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have one := step_steps M fill bk C hh k cap s (by omega) req
      have grow := plain_size (input M fill bk C hh) k s req
      rw [walk, Nat.succ_mul]
      simp only [step_value M fill bk C hh k cut t value s req]
      split
      · exact (Nat.add_le_add_right (Nat.add_le_add one
          (ih _ _ (query _) (by omega))) 26).trans (by unfold turnBound; omega)
      · exact (Nat.add_le_add_right (Nat.add_le_add_right one 3) 26).trans (by unfold turnBound; omega)

theorem walk_log (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    let tr := (walk M fill bk C hh k cut t value s a).value
    tr.log.length ≤ l ∧ ViewBound tr.log (q+1) := by
  induction a generalizing s l with
  | stop => simp [walk, halt, ViewBound]
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have grow := plain_size (input M fill bk C hh) k s req
      simp only [walk, step_value M fill bk C hh k cut t value s req]
      apply record_log k _ s (by omega)
      split
      · exact ih _ _ (query _) (by omega)
      · simp [halt, ViewBound]

variable {part : Partition m q L} (d : Classifier part) (i : Slot q) (r : Fin L)

def evaluate (tr : Transcript (User m)) : Tick Bool :=
  let g := d.run i tr
  (marker k i.val tr).both (g.map fun a ↦ decide (a = r))

theorem evaluate_value (tr : Transcript (User m)) :
    (evaluate k d i r tr).value = judge part k i r tr := by
  simp only [evaluate, Tick.both, Tick.map, marker_value, Classifier.correct, judge]

theorem evaluate_steps (limit : d.Within p) (tr : Transcript (User m))
    (log : tr.log.length ≤ q+1 ∧ ViewBound tr.log (q+1)) :
    (evaluate k d i r tr).steps ≤ markBound q + (p+1) + 1 :=
  Nat.add_le_add_right (Nat.add_le_add (marker_steps k i.val tr log)
    (Nat.add_le_add_right (limit i tr log.1 log.2) 1)) 1

def play (A : Player P n m) : Tick Bool :=
  let a := A (.inl (.ready (input M fill bk C hh).initial))
  let res := walk M fill bk C hh k cut t value (none, ∅) a
  let test := evaluate k d i r res.value
  ⟨test.value, res.steps + test.steps + 5⟩

theorem play_value (A : Player P n m) :
    (play M fill bk C hh k cut t value d i r A).value =
      judge part k i r ((((input M fill bk C hh).tree (monitor M C.book bk A) k).fill value).eval
        (ReadTree.cut cut t)) := by
  have eq := walk_value M fill bk C hh k cut t value (none, ∅)
    (A (.inl (.ready (input M fill bk C hh).initial))) 0 id
  exact (evaluate_value k d i r _).trans (congrArg (judge part k i r) eq)

def playBound (q h N p : Nat) := (q+1) * turnBound q h N + 3 + (markBound q + (p+1) + 1) + 5

theorem play_steps (cap : bk.length ≤ count m q h) (limit : d.Within p)
    {A : Player P n m} (queries : Game.QueryBound A (q+1)) :
    (play M fill bk C hh k cut t value d i r A).steps ≤ playBound q h (count m q h) p := by
  have init := queries (.inl (.ready (input M fill bk C hh).initial))
  have run := walk_steps M fill bk C hh k cut t value cap (none, ∅) init (Nat.zero_add _).le
  have log := walk_log M fill bk C hh k cut t value (none, ∅) init (Nat.zero_add _).le
  exact Nat.add_le_add_right (Nat.add_le_add run (evaluate_steps k d i r limit _ log)) 5

theorem play_poly {q h N p : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) :
    PolyBound (fun z ↦ playBound (q z) (h z) (N z) (p z)) :=
  let s := pq.add (PolyBound.const 1)
  let scanLog := Cost.scan_poly s (PolyBound.const 3)
  let mark := (((Cost.check_poly s s).add (PolyBound.const 2)).add
    ((scanLog.add scanLog).add (PolyBound.const 1))).add (PolyBound.const 1)
  let each := (step_poly pq ph pn).add (PolyBound.const 26)
  let read := (mark.add (pp.add (PolyBound.const 1))).add (PolyBound.const 1)
  (((s.mul each).add (PolyBound.const 3)).add read).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
