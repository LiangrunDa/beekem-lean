module

public import Proofs.BeeKEM.PPT.StageReplay
public import Proofs.BeeKEM.Security.CommonCostTrack

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Guarded

open IdealSecret (Bits)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Select.Meter (Actor)

variable {P : Suite} {M Q n h : Nat} {σ : Type}

def mode (c : Bool) (V : Actor.Code P M n σ) (d : Nat) : Actor.Code P M n (Nat × σ) :=
  { Compile.Track.wrap V d with
    move := fun s ↦ if c then Compile.Track.move V s else V.move s.2 }

def chooseMode (c : Bool) (A : Actor.Tagged P M n Q σ) : Actor.Tagged P M n Q (Nat × σ) :=
  fun tags ↦
    let x := A tags
    ⟨mode c x.value (Q+1), x.steps + 2⟩

def stagePlayer (c : Bool) (k : Nat) (A : Actor.Tagged P M n Q σ) : Derived.Tagged P n M Q :=
  let y : Derived.Tagged P n M Q := fun t ↦ Phase.player k (Q+1) Fin.elim0 (Actor.select A t)
  if c then Mass.tracked y else y

def checked (c : Bool) (k : Nat) (t : Transcript (User M)) : Transcript (User M) :=
  if c then t else { t with guess := t.guess && (Cost.check t.dag k t.log).value }

private theorem plain_compile (V : Actor.Code P M n σ) (q d : Nat) (a : σ) :
    (mode false V q).compile d (d,a) = V.compile d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have move : ((mode false V q).move (d+1,a)).value = (V.move a).value := rfl
    rw [Actor.compile, Actor.compile, move]
    cases (V.move a).value with
    | inl => rfl
    | inr r =>
      apply congrArg (Strategy.ask r)
      exact funext fun y ↦ ih (V.resume a y).value

theorem select_mode (c : Bool) (A : Actor.Tagged P M n Q σ) :
    Actor.select (chooseMode c A) = if c then Mass.tracked (Actor.select A) else Actor.select A := by
  cases c
  · funext tags y
    exact plain_compile (A tags).value (Q+1) (Q+1) ((A tags).value.boot y).value
  · exact Compile.Track.tracked A

theorem stage_run (c : Bool) (R : Mask M Q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (k : Nat) (A : Actor.Tagged P M n Q σ) (pad : Bits n) (j : Wide.Slot Q) (b : Bool)
    (v : Pack.Input P n M Q h) :
    checked c k ((game R hh g fill pad j b v).run ((player ((chooseMode c A) v.tags).value).player
      (Q+1)) k (fun _ ↦ false) ()) = Pack.transcript R hh g fill k (stagePlayer c k A) pad j b v := by
  rw [run_eq, select_mode]
  cases c
  · exact (checked_transcript R hh g fill k (Actor.select A) (Actor.select_queries A) pad j b v).symm
  · exact (tracked_transcript R hh g fill k (Actor.select A) (Actor.select_queries A) pad j b v).symm

theorem checked_accept (c : Bool) (k : Nat) (t : Transcript (User M)) :
    (if c then (checked c k t).guess = true else Game.Accept k true (checked c k t)) ↔
      (if c then t.guess = true else Game.Accept k true t) := by
  cases c
  · simp only [checked, Bool.false_eq_true, ite_false, Game.Accept, Bool.and_eq_true, Cost.check_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, h.1⟩⟩
  · rfl

end Proofs.BeeKEM.Security.PPT.Guarded
