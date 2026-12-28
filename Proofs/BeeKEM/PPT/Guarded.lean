module

public import Proofs.BeeKEM.PPT.Interaction
public import Proofs.BeeKEM.Security.CommonPackCostTranscript

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Guarded

open IdealSecret (Bits)
open Cost.Exposed (AnswerTo)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Select.Meter (Actor load prepare grids input step)

variable {P : Suite} {M Q n h : Nat} {σ : Type}

def player (V : Actor.Code P M n σ) :
    Actor (User M) (Option (AnswerTo (User M) P n)) (Option σ) where
  boot
    | some y => (V.boot y).map some
    | none => ⟨none, 1⟩
  move
    | some a => V.move a
    | none => ⟨.inl false, 1⟩
  resume
    | some a, some y => (V.resume a y).map some
    | _, _ => ⟨none, 1⟩

section

variable (R : Mask M Q) (hh : 0 < h) (fill : P.SK) (bk : Select.Book P)
    (C : Wide.Meter.Cache P M Q h) (limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) P → Bits n)

def session : Game (User M) Unit (Public.State (User M) P) (Option (AnswerTo (User M) P n)) where
  init _ _ := ((none, ∅), some (.inl (.ready (input R fill bk C hh).initial)))
  graph := Public.graph
  call k _ s req _ :=
    let a := (step R fill bk C hh k s req).value
    let y := if a.2 then some (Varying.Meter.reply limit t value req a.1) else none
    ⟨a.1.state, y, a.1.op, a.1.seen, a.1.autoWin⟩

private theorem record_eq {U S X Y : Type} (tr : Transcript U) (req : Request U)
    (a : Answer S X) (y : Y) :
    tr.record req (⟨a.state, y, a.op, a.seen, a.autoWin⟩ : Answer S Y) = tr.record req a := by
  cases req <;> rfl

private theorem execute_eq (V : Actor.Code P M n σ) (k d i : Nat)
    (s : Public.State (User M) P) (a : σ) :
    (session R hh fill bk C limit t value).execute k () (fun _ ↦ false) i s
      ((player V).compile d (some a)) =
      (V.guarded R fill bk C hh k limit t value d a s).value := by
  induction d generalizing i s a with
  | zero => rfl
  | succ d ih =>
    simp only [Actor.compile, player, Actor.guarded]
    cases (V.move a).value with
    | inl => rfl
    | inr req =>
      simp only [Game.execute, session, record_eq]
      cases (step R fill bk C hh k s req).value.2 with
      | false => cases d <;> rfl
      | true =>
        exact congrArg (fun tr ↦ Transcript.record tr req _) (ih (i + req.cost) _ _)

end

def game (R : Mask M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (j : Wide.Slot Q) (b : Bool) (v : Pack.Input P n M Q h) :
    Game (User M) Unit (Public.State (User M) P) (Option (AnswerTo (User M) P n)) :=
  let x := v.side.1.1.1
  let bk := (load R x).value
  let C := (prepare R fill j v.pool x v.frames).value
  let data := (grids g R j x v.side.2 v.keys).value
  session R hh fill bk C (cut Q b) (Position.extend v.side.1.1.2 pad) (Plain.read hh pad data)

theorem run_eq (R : Mask M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (pad : Bits n) (A : Actor.Tagged P M n Q σ) (j : Wide.Slot Q) (b : Bool)
    (v : Pack.Input P n M Q h) :
    (game R hh g fill pad j b v).run ((player (A v.tags).value).player (Q+1)) k
      (fun _ ↦ false) () = Pack.transcript R hh g fill k (Actor.select A) pad j b v := by
  rw [← Pack.Meter.replay_value]
  exact execute_eq R hh fill _ _ _ _ _ (A v.tags).value k (Q+1) 0 (none, ∅) _

end Proofs.BeeKEM.Security.PPT.Guarded
