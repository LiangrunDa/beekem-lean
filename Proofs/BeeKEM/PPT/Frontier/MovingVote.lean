module

public import Proofs.BeeKEM.PPT.Frontier.MovingSelect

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

variable (p : Inputs S W m q r) (u : Printed G)
    (sess : Session replayEncoding encBits) (a : Driver)

def legalAt (q : Nat → Nat) (x : Cell) (v : ProfileCode) : Bool :=
  decide (layerKeep v x.1.1.2 = height q x) && decide (layerKeep v x.2.1.1 = depth q x)

def vote (x : Cell) (f : MaskCode) (tr : Word) : Bool :=
  (decide (u.read (name q x,tr) = f.2) &&
    Inspect.walletOK (q (zAt x)) x.1.1.1.1.2 (left (right tr)) f) && u.test (name q x,tr)

def compute (x : Cell) : Bool :=
  let v := selected u sess a x
  legalAt q x v && vote u x (chosen u sess a x) (run sess a (x,v))

include p in
theorem compute_time (time : a.Time) :
    ComputableInPolyTime (compute u sess a) cellEnc encBool :=
  let v := selected_time p u sess a time
  let f := chosen_time p u sess a time
  let tr := (run_time sess time).comp (id'.prod v)
  let y := (name_time p).prod tr
  let read := u.readTime.comp y
  let clear := Inspect.walletOK_time (p.size.queries.comp zAt_time)
    card_time.fst'.fst'.snd' (left_time (right_time tr)) f
  bool_and' (bool_and' ((layerKeep_time v card_time.snd').decide_eq' (height_time p))
      ((layerKeep_time v rest_time.fst'.fst').decide_eq' (depth_time p)))
    (bool_and' (bool_and' (read.decide_eq' f.snd') clear) (u.testTime.comp y))

theorem legal_value (j : Fin (size L (Varying.height q) t.z)) (R : Profile (m t.z) (q t.z)) :
    legalAt q (inputAt t j w) (profileCode R) =
      accepts (H t.z) (index t j).2.val t.i t.j R :=
  congrArg₂ (· && ·)
    (congrArg (fun n ↦ decide (n = H t.z)) (layerKeep_value R t.i))
    (congrArg (fun n ↦ decide (n = (index t j).2.val)) (layerKeep_value R t.j))

theorem vote_value (j : Fin (size L (Varying.height q) t.z))
    (x : Adaptive.Rows (q t.z)) (y : Transcript (User (m t.z))) (b : DagBound (q t.z) y.dag) :
    let C := policy G t (index t j).1
    vote u (inputAt t j w) (maskBits (C.mask x)) (reportCode (q t.z) y) =
      Adaptive.ballot C ((G t.z t.k t.a t.i).test (index t j).1) t.k x y :=
  Bool.eq_iff_iff.mpr (by
    simp only [vote, name_value, u.readValue t _ y b, u.testValue t _ y b, Bool.and_eq_true,
      decide_eq_true_eq, Adaptive.ballot_iff, and_assoc]
    simp only [reportCode, right_pair, left_pair, maskBits, Adaptive.Policy.mask,
      List.ofFn_inj]
    exact and_congr Iff.rfl (and_congr
      (Inspect.walletOK_iff y.log t.k ((policy G t (index t j).1).mask x)) Iff.rfl))

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
