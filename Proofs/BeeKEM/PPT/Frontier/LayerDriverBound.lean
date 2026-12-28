module

public import Proofs.BeeKEM.PPT.Frontier.LayerLog

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

section

variable {M Q n h : Nat} {D : Suite}

private theorem short_call (R : Levels.Profile M Q) (hh : 0 < h) (fill : D.SK)
    (bk : Select.Book D) (side : Draw D M Q h) (C : Wide.Meter.Cache D M Q h)
    (limit : Nat) (tape : Nat → Bits n) (value : Public.Root (User M) D → Bits n)
    (k : Nat) (s : Public.State (User M) D) (req : Request (User M))
    (room : Public.boundary s.1 ≤ Q+2) :
    hostCall (session R hh fill bk side C limit tape value) k s (shortRequest Q req) =
      hostCall (session R hh fill bk side C limit tape value) k s req := by
  have same : (Levels.Meter.step R fill bk side C hh k s (shortRequest Q req)).value =
      (Levels.Meter.step R fill bk side C hh k s req).value := by
    have plain := shortRequest_plain (Levels.Meter.input R fill bk side C hh) k s req room
    cases req with
    | create u xs => cases xs <;> rfl
    | challenge | reveal | deliver => exact congrArg (fun a ↦ (a,true)) plain
    | _ => rfl
  simp only [hostCall, session, same, Varying.Meter.reply, shortRequest_cost]

end

variable (t : Seat m q r) (S : Setup P bits) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (R : Levels.Profile (m t.z) (q t.z)) (π : t.PolicyCode P bits σ)

theorem replaySize_lower (src : Word) : m t.z + (q t.z + 1) ≤ replaySize (replay t R src) := by
  simp only [replaySize, replay, replayEncoding, maskEncoding, packProfile, profileCode, maskBits,
    pair, frame, length_encProd, encBits_apply, List.length_ofFn]
  omega

def play (i : Nat) :=
  (Interaction.step (trialGame t S f v R) (t.runActor false π v) t.k (fun _ ↦ false) ())^[i]
    (Interaction.boot (trialGame t S f v R) (t.runActor false π v) t.k ())

theorem play_live (i : Nat) : let s := play t S f v R π i
    reached t S f v R s.st s.counter s.log s.autoWin ∧
    s.log.length ≤ i ∧ (t.runActor false π v).Reached s.log.length s.actor :=
  ⟨host_reached _ _ _ _, (Interaction.bounds (trialGame t S f v R) (t.runActor false π v)
    t.k (fun _ ↦ false) () i).2.2⟩

theorem report_reached :
    ∃ s i log win guess, reached t S f v R s i log win ∧ log.length ≤ q t.z + 1 ∧
      report t S f v R π = ⟨Public.graph s,log,guess,win⟩ := by
  let x := play t S f v R π (q t.z + 1)
  have live := play_live t S f v R π (q t.z + 1)
  rw [report, ← Interaction.run_eq]
  exact ⟨x.st, x.counter, x.log, x.autoWin, Actor.final ((t.runActor false π v).move x.actor).value,
    live.1, live.2.1, rfl⟩

variable {t S f v R π} {ch : Channel P bits m} {flex : Bool} {W : Wire P}
    {hd : HostCode P m} {u : Server} {src : Word}
    {a : Driver} {bound limit : Nat → Nat} {coef deg : Nat} {e : σ t.z → Word}

theorem shortRequest_serve {s i log win} (reach : reached t S f v R s i log win)
    (le : log.length ≤ q t.z + 1) (req : Request (User (m t.z))) :
    serve t S f v R s (shortRequest (q t.z) req) = serve t S f v R s req := by
  unfold serve trialGame game
  exact short_call _ _ _ _ _ _ _ _ _ _ _ req ((reached_boundary reach).trans
    (Nat.succ_le_succ le))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
