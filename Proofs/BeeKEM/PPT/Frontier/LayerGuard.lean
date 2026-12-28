module

public import Proofs.BeeKEM.PPT.Guarded
public import Proofs.BeeKEM.Security.SelectLevelsCostEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open IdealSecret (Bits)
open Cost.Exposed (AnswerTo)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Select.Meter (Actor load load_value)
open Levels.Meter (input step walk walk_value prepare prepare_value prepare_book grids grids_value)

variable {P : Suite} {M Q n h : Nat} {σ : Type}

section

variable (R : Levels.Profile M Q) (hh : 0 < h) (fill : P.SK) (bk : Select.Book P)
    (side : Draw P M Q h) (C : Wide.Meter.Cache P M Q h) (limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) P → Bits n)

def session : Game (User M) Unit (Public.State (User M) P) (Option (AnswerTo (User M) P n)) where
  init _ _ := ((none, ∅), some (.inl (.ready (input R fill bk side C hh).initial)))
  graph := Public.graph
  call k _ s req _ :=
    let a := (step R fill bk side C hh k s req).value
    let y := if a.2 then some (Varying.Meter.reply limit t value req a.1) else none
    ⟨a.1.state, y, a.1.op, a.1.seen, a.1.autoWin⟩

private theorem record_eq {U S X Y : Type} (tr : Transcript U) (req : Request U)
    (a : Answer S X) (y : Y) :
    tr.record req (⟨a.state, y, a.op, a.seen, a.autoWin⟩ : Answer S Y) = tr.record req a := by
  cases req <;> rfl

private theorem execute_eq (V : Actor.Code P M n σ) (k d i : Nat)
    (s : Public.State (User M) P) (a : σ) :
    (session R hh fill bk side C limit t value).execute k () (fun _ ↦ false) i s
      ((Guarded.player V).compile d (some a)) =
      (walk R fill bk side C hh k limit t value s (V.compile d a)).value := by
  induction d generalizing i s a with
  | zero => rfl
  | succ d ih =>
    simp only [Actor.compile, Guarded.player]
    cases (V.move a).value with
    | inl => rfl
    | inr req =>
      simp only [Game.execute, session, record_eq, walk]
      cases (step R fill bk side C hh k s req).value.2 with
      | false => cases d <;> rfl
      | true =>
        exact congrArg (fun tr ↦ Transcript.record tr req _) (ih (i + req.cost) _ _)

theorem session_eq (V : Actor.Code P M n σ) (k d : Nat) :
    (session R hh fill bk side C limit t value).run ((Guarded.player V).player d) k
      (fun _ ↦ false) () =
      ((((input R fill bk side C hh).tree
        (Levels.Gate.player (Levels.check R C.book) (Screen.player (known bk) (V.player d))) k).fill
          value).eval (ReadTree.cut limit t)) := by
  let hello := (V.boot (.inl (.ready (input R fill bk side C hh).initial))).value
  exact (execute_eq R hh fill bk side C limit t value V k d 0 (none, ∅) hello).trans
    (walk_value R fill bk side C hh k limit t value (none, ∅) (V.compile d hello) 0 id)

end

def game (R : Levels.Profile M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (i j : Wide.Slot Q) (b : Bool) (v : Pack.Input P n M Q h) :
    Game (User M) Unit (Public.State (User M) P) (Option (AnswerTo (User M) P n)) :=
  let x := v.side.1.1.1
  let bk := (load R.leaves x).value
  let C := (prepare R fill j v.pool x v.frames).value
  let data := (grids g R j x v.side.2 (v.tags j) v.keys).value
  session R hh fill bk x C (FlexEnd.At.cut i b) (Position.extend v.side.1.1.2 pad)
    (Plain.read hh pad data)

theorem run_eq (R : Levels.Profile M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (pad : Bits n) (A : Actor.Tagged P M n Q σ) (i j : Wide.Slot Q) (b : Bool)
    (v : Pack.Input P n M Q h) :
    (game R hh g fill pad i j b v).run ((Guarded.player (A v.tags).value).player (Q+1)) k
      (fun _ ↦ false) () =
      let x := v.side.1.1.1
      Levels.Meter.trace R hh fill k pad i b v.side (Levels.rebuild R j x v.pool v.frames)
        (book R.leaves x) (Levels.render R hh fill j v.pool x v.frames) (Actor.select A v.tags)
        (Levels.blend g R x v.side.2 j (v.tags j) v.keys) := by
  simp only [game, session_eq, input, load_value, prepare_book, prepare_value, grids_value]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
