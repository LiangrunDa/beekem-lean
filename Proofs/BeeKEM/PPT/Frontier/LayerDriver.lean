module

public import Proofs.BeeKEM.PPT.Frontier.LayerDriverBound

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

variable (t : Seat m q r) (S : Setup P bits) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (R : Levels.Profile (m t.z) (q t.z)) (π : t.PolicyCode P bits σ)

private def simulation (W : Wire P) (fmt : Format P bits m) (e : σ t.z → Word) : Trial Word :=
  { t.gameTrial S false f π v R.leaves W fmt (modeState e) with game := trialGame t S f v R }

variable {t S f v R π} {ch : Channel P bits m} {flex : Bool} {W : Wire P}
    {hd : HostCode P m} {u : Server} {src : Word}
    {a : Driver} {bound limit : Nat → Nat} {coef deg : Nat} {e : σ t.z → Word}

private theorem Serves.bounded
    (ok : Serves t S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (std : ch.Standard)
    (π : t.PolicyCode P bits σ) (i : Nat) (hi : i ≤ q t.z + 1) :
    let x := play t S f v R π i
    History (π v.tags).value (t.login W ch flex v) (ch.response t.z)
      (limit (replaySize (replay t R src))) x.log.length x.actor := by
  induction i with
  | zero =>
    obtain ⟨y,live⟩ : ∃ y, ((trialGame t S f v R).init t.k ()).2 = some y := ⟨_, rfl⟩
    have len := budget.start (replay t R src)
    rw [ok.start, live] at len
    change History _ _ _ _ 0
      ((t.runActor false π v).boot ((trialGame t S f v R).init t.k ()).2).value
    rw [live]
    exact history_boot _ _ _ _ _ _ y ((windowInput_length (q t.z + 1) _).trans len)
  | succ i ih =>
    have trace := play_live t S f v R π i
    have prior := ih (Nat.le_of_succ_le hi)
    rw [show play t S f v R π (i+1) = Interaction.step (trialGame t S f v R)
      (t.runActor false π v) t.k (fun _ ↦ false) () (play t S f v R π i) from
        Function.iterate_succ_apply' _ _ _]
    generalize play t S f v R π i = x at *
    cases asked : ((t.runActor false π v).move x.actor).value with
    | inl b =>
      rw [Interaction.step_of_stop _ _ _ _ _ asked]
      exact prior
    | inr req =>
      simp only [Interaction.step, asked, List.length_append, List.length_singleton]
      refine history_after _ _ _ _ _ _ prior req asked _ ?_
      intro y live
      change (serve t S f v R x.st req).reply = some y at live
      let req' := shortRequest (q t.z) req
      have le := lt_of_le_of_lt trace.2.1 hi
      have short : ((hd.format ch q flex).request t.z req').length ≤
          8 * replaySize (replay t R src) + 30 := by
        change (ch.request t.z req').length ≤ _
        rw [std]
        have := replaySize_lower t R src
        exact (shortRequest_length (q t.z) req).trans (by omega)
      have len := budget.call _ _ _ (ok.size _ _ _ _ trace.1 le.le) short
      rw [ok.call _ _ _ _ trace.1 le req'] at len
      dsimp only [req'] at len
      rw [shortRequest_serve trace.1 le.le, live] at len
      change (pair [true] (ch.response t.z y)).length ≤ _ at len
      simp only [pair, frame, length_encProd, encBits_apply] at len
      exact (Nat.le_add_left _ _).trans len

theorem Serves.result
    (ok : Serves t S f v R W (hd.format ch q flex) src u)
    (budget : u.Budget bound limit coef deg) (std : ch.Standard)
    (acts : Acts a (π v.tags).value (ch.request t.z) (t.login W ch flex v) (ch.response t.z)
      e (q t.z + 1) bound) :
    (u.session coef deg).apply (wrapDriver false a) (replay t R src) =
      hd.report t.z (report t S f v R π) := by
  let E := simulation t S f v R π W (hd.format ch q flex) e
  let V := (π v.tags).value
  have faithful : E.Faithful (wrapDriver false a) u.system (replay t R src) := by
    refine ⟨ok.start, ?_, ?_, ?_, ?_, ?_⟩
    · exact wrapDriver_boot false V (q t.z+1) e _ _ (acts.boot _)
    · intro i hi
      rw [ok.count] at hi
      rw [← command_action]
      have trace := (play_live t S f v R π i).2
      apply wrapDriver_move false V (q t.z+1) e (ch.request t.z)
      intro j s eq
      exact acts.move _ s (guarded_reached trace.2 j s eq).2 (trace.1.trans hi)
    · rintro _ ⟨i,hi,rfl⟩ req _
      rw [ok.count] at hi
      have trace := play_live t S f v R π i
      exact ok.call _ _ _ _ trace.1 (lt_of_le_of_lt trace.2.1 hi) req
    · rintro _ ⟨i,hi,rfl⟩ req asked
      rw [ok.count] at hi
      have trace := (play_live t S f v R π i).2
      apply wrapDriver_resume false V (q t.z+1) e (ch.response t.z) _ _ req asked
      intro j s y eq _ move
      exact acts.resume _ s (guarded_reached trace.2 j s eq).2 (lt_of_le_of_lt trace.1 hi) req move y
    · intro guess
      rw [ok.count]
      have trace := play_live t S f v R π (q t.z+1)
      exact ok.emit _ _ _ _ trace.1 trace.2.1 guess
  have fits : E.Fits replayEncoding (replay t R src) coef deg (u.system.count (replay t R src)) := by
    rw [ok.count]
    intro i hi
    let x := play t S f v R π i
    have trace := play_live t S f v R π i
    have le := trace.2.1.trans hi
    have size := ok.size _ _ _ _ trace.1 le
    have mem := history_size V (q t.z+1) false _ _ _ e _ trace.2.2
      (ok.bounded budget std π i hi) (fun s reach ↦ acts.size _ _ s reach le)
    have lower := replaySize_lower t R src
    change (frame (hd.host t.z x.st x.counter x.log x.autoWin, modeState e x.actor)).length ≤ _
    simp only [frame, length_encProd, encBits_apply]
    refine le_trans ?_ (budget.frame (replay t R src))
    change (hd.host t.z x.st x.counter x.log x.autoWin).length ≤ _ at size
    change (modeState e x.actor).length ≤ _ at mem
    omega
  have eq := faithful.run fits
  rw [ok.count] at eq
  exact eq

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
