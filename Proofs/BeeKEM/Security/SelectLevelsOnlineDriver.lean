module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineMove
public import Proofs.BeeKEM.Security.SelectLevelsCostRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

open Cost.Exposed (AnswerTo)
open Varying.Meter (reply reading)

abbrev Plan (P : Suite) (n m : Nat) := Strategy (User m) (AnswerTo (User m) P n)

structure Driver (P : Suite) (n m : Nat) where
  input : Public.Inputs (User m) P
  test : Nat → Nat → P.PK → Bool
  has : P.PK → Bool
  output : Public.Root (User m) P → Bits n

namespace Driver

variable (D : Driver P n m) (k cut : Nat) (bits : Nat → Bits n)

def answer (req : Request (User m)) (f : Public.Frame (User m) P) :=
  reply cut bits D.output req f

def pass (req : Request (User m)) (f : Public.Frame (User m) P) :=
  let y := D.answer cut bits req f
  Gate.pass D.test req y && Screen.pass D.has req y

def halt (s : Public.State (User m) P) (b : Bool) : Transcript (User m) :=
  ⟨Public.graph s,[],b,false⟩

def run (s : Public.State (User m) P) : Plan P n m → Transcript (User m)
  | .stop b => halt s b
  | .ask req next =>
    let f := D.input.plain k s req
    let z := if D.pass cut bits req f then
        run f.state (next (D.answer cut bits req f))
      else halt f.state false
    z.record req f

theorem run_value {T : Type} (s : Public.State (User m) P) (a : Plan P n m)
    (j : Nat) (save : Transcript (User m) → T) :
    save (D.run k cut bits s a) =
      (((D.input.script k s j save
        (Gate.guard D.test (Screen.guard D.has a))).fill D.output).eval
        (ReadTree.cut cut bits)) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask req next ih =>
    rw [run,Meter.guard_ask,Public.Inputs.script]
    simp only [pass,answer,reading]
    split
    · rename_i ok
      erw [ite_eq_left ok]
      let f := D.input.plain k s req
      exact ih (reply cut bits D.output req f) f.state (j + req.cost) (fun x ↦ save (x.record req f))
    rename_i stop
    erw [ite_eq_right stop]
    rfl

theorem clean (s : Public.State (User m) P) (reg : Regular s.1) (a : Plan P n m) :
    ∀ j, 0 ∉ (D.run k cut bits s a).dag.past j := by
  induction a generalizing s with
  | stop => exact reg.clean
  | ask req next ih =>
    have mv := Move.plain D.input k s reg req
    rw [run]
    dsimp only
    split
    · exact ih _ _ mv.reg
    exact mv.reg.clean

theorem later (s : Public.State (User m) P) (reg : Regular s.1) (a : Plan P n m)
    {b : Nat} (late : b < Public.boundary s.1) :
    Later b (Public.graph s) (D.run k cut bits s a) := by
  induction a generalizing s with
  | stop => exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  | ask req next ih =>
    let f := D.input.plain k s req
    have mv := Move.plain D.input k s reg req
    have same (j : Nat) (le : j ≤ b) : (Public.graph f.state).past j = (Public.graph s).past j :=
      mv.past _ (le.trans_lt late)
    have out : ∀ z, Roster.item (req.record f) = some z → z.1 = 0 ∨ b < z.1 :=
      fun z hz ↦ (mv.lower _ hz).imp_right late.trans_le
    rw [run]
    dsimp only
    split
    · exact (ih _ _ mv.reg (late.trans_le (D.input.plain_mono k s req))).record same out
    have stop : Later b (Public.graph f.state) (halt f.state false) :=
      ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    exact stop.record same out

def rest (f : Public.Frame (User m) P) (req : Request (User m))
    (next : AnswerTo (User m) P n → Plan P n m) :=
  if D.pass cut bits req f then next (D.answer cut bits req f) else Strategy.stop false

theorem ask (s : Public.State (User m) P) (req : Request (User m))
    (next : AnswerTo (User m) P n → Plan P n m) :
    let f := D.input.plain k s req
    D.run k cut bits s (.ask req next) =
      (D.run k cut bits f.state (D.rest cut bits f req next)).record req f := by
  rw [run]
  simp only [rest]
  split <;> rfl

end Driver

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
