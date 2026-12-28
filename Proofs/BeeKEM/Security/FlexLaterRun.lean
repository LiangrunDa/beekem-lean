module

public import Proofs.BeeKEM.Security.FlexLaterLookup

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Later.Meter

open Cost (Tick ViewBound)
open Cost.Exposed (size AnswerTo plain_size plain_view)
open Wide.Meter (Cache)
open Varying.Meter (reply reading)
open IdealSecret

variable {P : Suite} {n m q h l : Nat} {i : Slot q} {T : Type}
    (fill : P.SK) (bk : Book P i) (C : Cache P m q h) (hh : 0 < h) (k cut : Nat)
    (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)

def halt (s : Public.State (User m) P) (b : Bool) : Tick (Transcript (User m)) :=
  ⟨⟨Public.graph s, [], b, false⟩, 3⟩

def walk (s : Public.State (User m) P) :
    Strategy (User m) (AnswerTo (User m) P n) → Tick (Transcript (User m))
  | .stop b => halt s b
  | .ask req next =>
    let a := step fill bk C hh k s req
    let r := a.value.1
    let z := if a.value.2 then
        walk r.state (next (reply cut t value req r))
      else halt r.state false
    ⟨z.value.record req r, a.steps + z.steps + 26⟩

theorem walk_value (s : Public.State (User m) P) (a : Strategy (User m) (AnswerTo (User m) P n))
    (j : Nat) (save : Transcript (User m) → T) :
    save (walk fill bk C hh k cut t value s a).value =
      ((((input fill bk C hh).script k s j save (Screen.guard (known bk) a)).fill value).eval
        (ReadTree.cut cut t)) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask req next ih =>
    rw [walk, Screen.guard, Public.Inputs.script]
    simp only [step_value fill bk C hh k s req cut t value, reading]
    split
    · let r := (input fill bk C hh).plain k s req
      exact ih (reply cut t value req r) r.state (j + req.cost) (fun x ↦ save (x.record req r))
    · rfl

def turnBound (q h N : Nat) := stepBound q h N + 26

theorem walk_steps (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    (walk fill bk C hh k cut t value s a).steps ≤ l * turnBound q h (count m q h) + 3 := by
  induction a generalizing s l with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have one := step_steps fill bk C hh k s (by omega) req
      have grow := plain_size (input fill bk C hh) k s req
      rw [walk, Nat.succ_mul]
      simp only [step_value fill bk C hh k s req cut t value]
      split
      · exact (Nat.add_le_add_right (Nat.add_le_add one
          (ih _ _ (query _) (by omega))) 26).trans (by unfold turnBound; omega)
      · exact (Nat.add_le_add_right (Nat.add_le_add_right one 3) 26).trans (by unfold turnBound; omega)

theorem record_log (I : Public.Inputs (User m) P) (s : Public.State (User m) P)
    (room : size s.1 ≤ q+1) (req : Request (User m)) (tr : Transcript (User m))
    (prior : tr.log.length ≤ l ∧ ViewBound tr.log (q+1)) :
    (tr.record req (I.plain k s req)).log.length ≤ l+1 ∧
      ViewBound (tr.record req (I.plain k s req)).log (q+1) := by
  refine ⟨Nat.succ_le_succ prior.1, ?_⟩
  intro u v mem
  rcases List.mem_cons.mp mem with eq | old
  · cases req <;> simp [Request.record] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact (plain_view I k s _).trans room
  · exact prior.2 _ _ old

theorem walk_log (s : Public.State (User m) P)
    {a : Strategy (User m) (AnswerTo (User m) P n)} (query : a.Within l)
    (room : size s.1 + l ≤ q+1) :
    let tr := (walk fill bk C hh k cut t value s a).value
    tr.log.length ≤ l ∧ ViewBound tr.log (q+1) := by
  induction a generalizing s l with
  | stop => simp [walk, halt, ViewBound]
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have grow := plain_size (input fill bk C hh) k s req
      simp only [walk, step_value fill bk C hh k s req cut t value]
      apply record_log k _ s (by omega)
      split
      · exact ih _ _ (query _) (by omega)
      · simp [halt, ViewBound]

open Cost (someOf someOf_steps scanBound scan_poly checkBound check_poly)
open Cost.Selected (post post_steps)

def marker (k index : Nat) (tr : Transcript (User m)) : Tick Bool :=
  let ch := someOf tr.log (fun r ↦ ⟨Screen.challengeAt (index+1) r, 3⟩)
  let up := someOf tr.log (fun r ↦ ⟨Screen.updateAt (index+1) r, 3⟩)
  (post k (some tr)).both (ch.both up)

theorem marker_value (index : Nat) (tr : Transcript (User m)) :
    (marker k index tr).value = Screen.judge k index tr := by
  rw [Bool.eq_iff_iff]
  simp [marker, Screen.judge, List.any_eq_true, post, verdict]

def markBound (q : Nat) :=
  checkBound (q+1) (q+1) + 2 + (scanBound (q+1) 3 + scanBound (q+1) 3 + 1) + 1

theorem marker_steps (index : Nat) (tr : Transcript (User m))
    (log : tr.log.length ≤ q+1 ∧ ViewBound tr.log (q+1)) :
    (marker k index tr).steps ≤ markBound q := by
  simp only [marker, Tick.both, markBound]
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add
  · exact post_steps (fun _ e ↦ by cases e; exact log)
  · apply Nat.add_le_add_right _ 1
    exact Nat.add_le_add (someOf_steps (p := 3) log.1 (fun _ _ ↦ le_rfl))
      (someOf_steps (p := 3) log.1 (fun _ _ ↦ le_rfl))

def play (A : Player P n m) : Tick Bool :=
  let a := A (.inl (.ready (input fill bk C hh).initial))
  let res := walk fill bk C hh k cut t value (none, ∅) a
  let test := marker k i.val res.value
  ⟨test.value, res.steps + test.steps + 5⟩

theorem play_value (A : Player P n m) :
    (play fill bk C hh k cut t value A).value =
      Screen.judge k i.val ((((input fill bk C hh).tree (Screen.player (known bk) A) k).fill value).eval
        (ReadTree.cut cut t)) := by
  have eq := walk_value fill bk C hh k cut t value (none, ∅)
    (A (.inl (.ready (input fill bk C hh).initial))) 0 id
  exact (marker_value k i.val _).trans (congrArg (Screen.judge k i.val) eq)

def playBound (q h N : Nat) := (q+1) * turnBound q h N + 3 + markBound q + 5

theorem play_steps {A : Player P n m} (queries : Game.QueryBound A (q+1)) :
    (play fill bk C hh k cut t value A).steps ≤ playBound q h (count m q h) := by
  have init := queries (.inl (.ready (input fill bk C hh).initial))
  have run := walk_steps fill bk C hh k cut t value (none, ∅) init (Nat.zero_add _).le
  have log := walk_log fill bk C hh k cut t value (none, ∅) init (Nat.zero_add _).le
  exact Nat.add_le_add_right (Nat.add_le_add run (marker_steps k i.val _ log)) 5

theorem play_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h) (pn : PolyBound N) :
    PolyBound (fun z ↦ playBound (q z) (h z) (N z)) :=
  let s := pq.add (PolyBound.const 1)
  let scanLog := scan_poly s (PolyBound.const 3)
  let mark := (((check_poly s s).add (PolyBound.const 2)).add
    ((scanLog.add scanLog).add (PolyBound.const 1))).add (PolyBound.const 1)
  let each := (step_poly pq ph pn).add (PolyBound.const 26)
  (((s.mul each).add (PolyBound.const 3)).add mark).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Later.Meter
