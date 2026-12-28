module

public import Proofs.BeeKEM.PPT.Guarded
public import Proofs.BeeKEM.Security.PhasePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Guarded

open IdealSecret (Bits)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Select.Meter (input load prepare grids load_value prepare_book prepare_value grids_value
  step_value walk walk_value)
open Varying.Meter (reply)

variable {P : Suite} {M Q n h : Nat}

private theorem send_eq {U : Type} {i hi : Nat} (r : Request U) (lt : i < hi) :
    Phase.send 0 hi i r = r := by
  cases r <;> simp [Phase.send, lt]

private theorem respond_eq {U : Type} (i : Nat) (r : Request U) (y : Phase.Answer U P n) :
    Phase.respond Fin.elim0 i r y = y := by
  cases r with
  | challenge =>
    rcases y with y | (_ | y) <;> simp [Phase.respond]
  | _ => rfl

private theorem cost_le {U : Type} (r : Request U) : r.cost ≤ 1 := by
  cases r <;> simp [Request.cost]

private theorem tracked_wrap {U : Type} [DecidableEq U] (k hi : Nat) (g : Phase.Seen U P)
    (qs : List (Query U)) (i d : Nat) (a : Phase.Play U P n)
    (fit : a.Within d) (bound : i + d ≤ hi) :
    Mass.acceptAll (Phase.wrap k hi Fin.elim0 g qs i a) = Mass.acceptAll a := by
  induction a generalizing g qs i d with
  | stop => rfl
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Phase.wrap, send_eq r (by omega), Mass.acceptAll, Mass.acceptAll]
      apply congrArg (Strategy.ask r)
      funext y
      rw [respond_eq]
      exact ih y _ _ _ d (fit y) (by have := cost_le r; omega)

theorem tracked_transcript (R : Mask M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Derived.Tagged P n M Q) (lim : ∀ tags, Game.QueryBound (A tags) (Q+1))
    (pad : Bits n) (j : Wide.Slot Q) (b : Bool) (v : Pack.Input P n M Q h) :
    Pack.transcript R hh g fill k (Mass.tracked (fun t ↦ Phase.player k (Q+1) Fin.elim0 (A t)))
      pad j b v = Pack.transcript R hh g fill k (Mass.tracked A) pad j b v := by
  refine congrArg (fun B ↦ Pack.transcript R hh g fill k B pad j b v) ?_
  funext tags y
  exact tracked_wrap k (Q+1) none [] 0 (Q+1) (A tags y) (lim tags y) (Nat.zero_add _).le

private theorem reply_eq (limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) P → Bits n) (r : Request (User M)) (a : Public.Frame (User M) P) :
    reply limit t value r a = Public.responseAt
      (fun p ↦ if r.cost = 1 ∧ p.op - 1 < limit then t (p.op - 1) else value p)
      t (fun _ ↦ true) 0 r a := by
  cases e : a.reply with
  | inl => simp [reply, Public.responseAt, e]
  | inr z =>
    cases z with
    | none => simp [reply, Public.responseAt, e]
    | some p => cases r <;> simp [reply, Public.responseAt, e]

private theorem journal (I : Public.Inputs (User M) P) (k limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) P → Bits n) (s : Public.State (User M) P) (r : Request (User M)) :
    let a := I.plain k s r
    let y := reply limit t value r a
    Phase.advance s.1 r y = a.state.1 ∧ Phase.record s.1 r y = r.record a := by
  dsimp only
  rw [reply_eq]
  exact ⟨Phase.advance_eq I k s.1 r s.2 _ t (fun _ ↦ true) 0,
    Phase.record_group I k s.1 r s.2 _ t (fun _ ↦ true) 0⟩

private theorem checked_walk (R : Mask M Q) (hh : 0 < h) (fill : P.SK) (bk : Select.Book P)
    (C : Wide.Meter.Cache P M Q h) (k limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) P → Bits n) (s : Public.State (User M) P)
    (qs : List (Query (User M))) (i d : Nat) (a : Phase.Play (User M) P n)
    (fit : a.Within d) (bound : i + d ≤ Q+1) :
    (walk R fill bk C hh k limit t value s (Phase.wrap k (Q+1) Fin.elim0 s.1 qs i a)).value =
      let tr := (walk R fill bk C hh k limit t value s a).value
      { tr with guess := tr.guess && (Cost.check tr.dag k (qs.reverse ++ tr.log)).value } := by
  induction a generalizing s qs i d with
  | stop =>
    simp only [Phase.wrap, walk, Later.Meter.halt, List.append_nil]
    rfl
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨advance, record⟩ := journal (input R fill bk C hh) k limit t value s r
      rw [Phase.wrap, send_eq r (by omega)]
      simp only [walk, step_value R fill bk C hh k limit t value s r, respond_eq, advance, record]
      split
      · rw [ih _ _ _ _ d (fit _) (by have := cost_le r; omega)]
        simp only [Transcript.record, List.reverse_cons, List.append_assoc, List.singleton_append]
      · rfl

private theorem replay_walk (R : Mask M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Derived.Tagged P n M Q) (pad : Bits n) (j : Wide.Slot Q) (b : Bool)
    (v : Pack.Input P n M Q h) :
    let x := v.side.1.1.1
    let bk := (load R x).value
    let C := (prepare R fill j v.pool x v.frames).value
    let data := (grids g R j x v.side.2 v.keys).value
    let play := A v.tags (.inl (.ready (input R fill bk C hh).initial))
    Pack.transcript R hh g fill k A pad j b v =
      (walk R fill bk C hh k (cut Q b) (Position.extend v.side.1.1.2 pad)
        (Plain.read hh pad data) (none, ∅) play).value := by
  intro x bk C data play
  have eq := walk_value R fill bk C hh k (cut Q b) (Position.extend v.side.1.1.2 pad)
    (Plain.read hh pad data) (none, ∅) play 0 id
  refine Eq.trans ?_ eq.symm
  simp only [play, bk, C, data, input, load_value, prepare_book, prepare_value, grids_value]
  rfl

theorem checked_transcript (R : Mask M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Derived.Tagged P n M Q) (lim : ∀ tags, Game.QueryBound (A tags) (Q+1))
    (pad : Bits n) (j : Wide.Slot Q) (b : Bool) (v : Pack.Input P n M Q h) :
    Pack.transcript R hh g fill k (fun t ↦ Phase.player k (Q+1) Fin.elim0 (A t)) pad j b v =
      let t := Pack.transcript R hh g fill k A pad j b v
      { t with guess := t.guess && (Cost.check t.dag k t.log).value } := by
  rw [replay_walk, replay_walk]
  exact checked_walk R hh fill _ _ k _ _ _ (none, ∅) [] 0 (Q+1) _ (lim v.tags _) (Nat.zero_add _).le

end Proofs.BeeKEM.Security.PPT.Guarded
