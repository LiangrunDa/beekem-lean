module

public import Proofs.BeeKEM.PPT.Frontier.MovingIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Moving

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r}

open Fields.Layers (packProfile packProfile_time report replay report_reached reached_bound
  trialGame run_eq Serves)
open Live.Wide.Select.Common
open Select.Meter (Actor)

variable {σ : Nat → Type} {flex : Bool}
    {t : Seat m q r} {v : t.Scene P bits} {w : Word} {π : t.PolicyCode P bits σ}
    {srv : Server} {D : Driver} {bound limit : Nat → Nat} {coef deg : Nat}
    {e : σ t.z → Word}

local notation "H" => Varying.height q
local notation "N" => size L H
local notation "inputAt" => Fields.Layers.address

def prepare (x : Cell × ProfileCode) : ReplayInput :=
  ((((x.1.1.1.1),(x.1.1.1.2,x.1.2.1.1),x.1.2.1.2),x.1.2.2),packProfile x.2)

theorem prepare_time :
    ComputableInPolyTime prepare (encProd cellEnc profileEncoding) replayEncoding := by
  have x := ComputableInPolyTime.fst cellEnc profileEncoding
  have v := ComputableInPolyTime.snd cellEnc profileEncoding
  have a := card_time.comp x
  have y := rest_time.comp x
  have addr := a.fst'.prod ((a.snd'.prod y.fst'.fst').prod y.fst'.snd')
  exact (addr.prod y.snd').prod (packProfile_time.comp v)

def run (u : Session replayEncoding encBits) (a : Driver) (x : Cell × ProfileCode) : Word :=
  u.apply (wrapDriver false a) (prepare x)

theorem run_time (u : Session replayEncoding encBits) {a : Driver} (time : a.Time) :
    ComputableInPolyTime (run u a) (encProd cellEnc profileEncoding) encBits :=
  (u.poly _ (wrapDriver_time false time)).comp prepare_time

def recordAt (t : Seat m q r) (S : Setup P bits) (flex : Bool)
    (v : t.Scene P bits) (π : t.PolicyCode P bits σ) :=
  record (Varying.positive q t.z) (flavor S flex t.z) (S.fill t.z) t.k (S.pad t.z)
    t.i t.j t.b v.pool v.side (v.tags t.j) (Actor.select π v.tags) v.frames v.keys

theorem record_eq (t : Seat m q r) (S : Setup P bits) (flex : Bool)
    (v : t.Scene P bits) (π : t.PolicyCode P bits σ) (R : Profile (m t.z) (q t.z)) :
    report t S (flavor S flex t.z) v R π = recordAt t S flex v π R := by
  rw [report,trialGame,Ticket.runActor,run_eq,Guarded.select_mode]
  rfl

theorem record_bound (t : Seat m q r) (S : Setup P bits) (flex : Bool)
    (v : t.Scene P bits) (π : t.PolicyCode P bits σ) (R : Profile (m t.z) (q t.z)) :
    DagBound (q t.z) (recordAt t S flex v π R).dag := by
  obtain ⟨s,i,log,win,guess,h,le,tr⟩ :=
    report_reached t S (flavor S flex t.z) v R π
  rw [← record_eq, tr]
  exact reached_bound h le

theorem run_value (a : Fin (N t.z))
    (ok : ∀ R, Serves t S (flavor S flex t.z) v R W (Host.format S W m q flex) w srv)
    (budget : srv.Budget bound limit coef deg)
    (acts : Acts D (π v.tags).value ((channel S W m).request t.z)
      (t.login W (channel S W m) flex v) ((channel S W m).response t.z) e (q t.z + 1) bound)
    (R : Profile (m t.z) (q t.z)) :
    run (srv.session coef deg) D (inputAt t a w,profileCode R) =
      reportCode (q t.z) (recordAt t S flex v π R) := by
  rw [← record_eq]
  exact Serves.result (π := π) (hd := historyHost W m q)
    (ch := channel S W m) (flex := flex) (ok R) budget channel_standard acts

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
