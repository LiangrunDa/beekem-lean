module

public import Proofs.BeeKEM.Security.RawPrograms
public import Proofs.BeeKEM.Security.FlexLaterCache
public import Proofs.BeeKEM.Security.PlainMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain.Meter

open Cost (Tick ViewBound)
open Cost.Exposed (size AnswerTo plain_size)
open Wide.Meter (Cache)
open Varying.Meter (reply reading)
open Later (Book known expose)
open Later.Meter (halt record_log marker marker_value marker_steps markBound)
open IdealSecret

variable {P : Suite} {n m q h l : Nat} {i : Slot q} {T : Type}
    (fill : P.SK) (bk : Book P i) (C : Cache P m q h) (hh : 0 < h) (k cut : Nat)
    (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)

def input := expose fill bk (clip q h (C.inputs hh))

def step (s : Public.State (User m) P) (req : Request (User m)) :
    Tick (Public.Frame (User m) P × Bool) :=
  match s.1, req with
  | some g, .update u =>
    if ((g.tree u).key u).isSome then
      let a := Wide.Meter.patch C hh u g
      let d := width q h g.rank (g.tree u).depth
      let patch := Patch.mk a.value.personal (a.value.layers.reverse.take d).reverse
      let o := g.issue u (.update u patch ((g.tree u).direct u))
      ⟨(⟨(o.state, s.2), .inl o.reply, o.op, o.seen, false⟩, true),
        a.steps + 3 * a.value.layers.length + 22⟩
    else ⟨(⟨(some g, s.2), .inl .denied, 0, ∅, false⟩, true), 6⟩
  | _, _ => Later.Meter.step fill bk C hh k s req

theorem step_value (s : Public.State (User m) P) (req : Request (User m)) :
    (step fill bk C hh k s req).value =
      let a := (input fill bk C hh).plain k s req
      (a, Screen.pass (known bk) req (reply cut t value req a)) := by
  rcases s with ⟨_ | g, used⟩
  · cases req <;> simp only [step, Later.Meter.step_value fill bk C hh k _ _ cut t value] <;>
      try rfl
    rename_i u xs
    cases xs <;> rfl
  · cases req with
    | update u =>
      simp only [step, Wide.Meter.patch_value, input, expose, clip, Public.Inputs.plain,
        Public.Inputs.process, Screen.pass]
      split <;> rfl
    | create u xs =>
      simp only [step, Later.Meter.step_value fill bk C hh k _ _ cut t value]
      cases xs <;> rfl
    | _ =>
      simp only [step, Later.Meter.step_value fill bk C hh k _ _ cut t value]
      rfl

def stepBound (q h N : Nat) := Later.Meter.stepBound q h N + 4

theorem step_steps (s : Public.State (User m) P) (room : size s.1 ≤ q+1)
    (req : Request (User m)) :
    (step fill bk C hh k s req).steps ≤ stepBound q h (count m q h) := by
  unfold step
  split
  · rename_i g u eq
    rw [eq] at room
    split
    · have len : (Wide.Meter.patch C hh u g).value.layers.length = h := by
        simp [Wide.Meter.patch_value, Cache.inputs, machine, packet]
      have bound := Wide.Meter.patch_steps C hh u g room
      simp only [len, stepBound, Later.Meter.stepBound, Varying.Meter.clipBound]
      omega
    · change 6 ≤ _
      unfold stepBound Later.Meter.stepBound
      omega
  · exact (Later.Meter.step_steps fill bk C hh k s room _).trans (Nat.le_add_right _ _)

def turnBound (q h N : Nat) := stepBound q h N + 26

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
    simp only [step_value fill bk C hh k cut t value s req, reading]
    split
    · let r := (input fill bk C hh).plain k s req
      exact ih (reply cut t value req r) r.state (j + req.cost) (fun x ↦ save (x.record req r))
    · rfl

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
      simp only [step_value fill bk C hh k cut t value s req]
      split
      · exact (Nat.add_le_add_right (Nat.add_le_add one
          (ih _ _ (query _) (by omega))) 26).trans (by unfold turnBound; omega)
      · exact (Nat.add_le_add_right (Nat.add_le_add_right one 3) 26).trans (by unfold turnBound; omega)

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
      simp only [walk, step_value fill bk C hh k cut t value s req]
      apply record_log k _ s (by omega)
      split
      · exact ih _ _ (query _) (by omega)
      · simp [halt, ViewBound]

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
  let scanLog := Cost.scan_poly s (PolyBound.const 3)
  let mark := (((Cost.check_poly s s).add (PolyBound.const 2)).add
    ((scanLog.add scanLog).add (PolyBound.const 1))).add (PolyBound.const 1)
  let each := ((Later.Meter.step_poly pq ph pn).add (PolyBound.const 4)).add (PolyBound.const 26)
  (((s.mul each).add (PolyBound.const 3)).add mark).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Wide.Plain.Meter
