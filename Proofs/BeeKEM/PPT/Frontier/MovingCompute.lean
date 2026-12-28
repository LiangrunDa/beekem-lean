module

public import Proofs.BeeKEM.PPT.Frontier.MovingVote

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

theorem compute_value (u : Printed G) (j : Fin (size L (Varying.height q) t.z))
    (ok : ∀ R, Serves t S (flavor S flex t.z) v R W (Host.format S W m q flex) w srv)
    (budget : srv.Budget bound limit coef deg)
    (acts : Acts D (π v.tags).value ((channel S W m).request t.z)
      (t.login W (channel S W m) flex v) ((channel S W m).response t.z) e (q t.z + 1) bound) :
    compute u (srv.session coef deg) D (inputAt t j w) =
      let J := batch G H t.z t.k t.a t.i
      Adaptive.output (J.policy j) (J.depth j) (J.test j)
        (Varying.positive q t.z) (flavor S flex t.z) (S.fill t.z) t.k (S.pad t.z)
        t.i t.j t.b v.pool v.side (v.tags t.j) (Actor.select π v.tags) v.frames v.keys :=
  let x := inputAt t j w
  let sess := srv.session coef deg
  let R := recordAt t S flex v π
  let hh := Varying.positive q t.z
  let C := policy G t (index t j).1
  let y := C.index hh R
  let B := C.mask y
  let c := solve hh (fun d : Levels.Online.Code B (H t.z) ↦ R d.profile)
  let exec := run_value (π := π) j ok budget acts
  let same := chosen_value (π := π) u sess D j exec
  let picked := selected_value (π := π) u sess D j exec
  let cfg := fun (f : MaskCode) (r : ProfileCode) ↦
    legalAt q x r && vote u x f (run sess D (x,r))
  let check : vote u x (maskBits B) (run sess D (x,profileCode c.profile)) =
      Adaptive.ballot C ((G t.z t.k t.a t.i).test (index t j).1) t.k y (R c.profile) :=
    (congrArg (vote u x (maskBits B)) (exec c.profile)).trans
      (vote_value u j y (R c.profile) (record_bound t S flex v π _))
  (congrArg₂ cfg same picked).trans (congrArg₂ (· && ·) (legal_value j c.profile) check)

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
