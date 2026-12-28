module

public import Proofs.BeeKEM.PPT.Frontier.MovingReplay
public import Proofs.BeeKEM.PPT.Frontier.MovingSolve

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

def chosen (x : Cell) : MaskCode :=
  let start := u.initial ∘ name q
  (start x,(finish (m ∘ zAt) (q ∘ zAt) (height q) start (fun y ↦ u.read (name q y.1,y.2))
    (run sess a) x).1.2)

def selected (x : Cell) :=
  settled (m ∘ zAt) (q ∘ zAt) (height q) (chosen u sess a) (run sess a) x

include p in
theorem chosen_time (time : a.Time) :
    ComputableInPolyTime (chosen u sess a) cellEnc maskEncoding := by
  have first := u.initTime.comp (name_time p)
  have w := ComputableInPolyTime.fst cellEnc encBits
  have tr := ComputableInPolyTime.snd cellEnc encBits
  have getRow := u.readTime.comp (((name_time p).comp w).prod tr)
  have hf := finish_time (p.size.members.comp zAt_time) (p.size.queries.comp zAt_time)
    (height_time p) first getRow (run_time sess time)
  exact first.prod hf.fst'.snd'

include p in
theorem selected_time (time : a.Time) :
    ComputableInPolyTime (selected u sess a) cellEnc profileEncoding :=
  settled_time (p.size.members.comp zAt_time) (p.size.queries.comp zAt_time) (height_time p)
    (chosen_time p u sess a time) (run_time sess time)

variable (j : Fin (size L (Varying.height q) t.z))
    (ok : ∀ R, run sess a (inputAt t j w,profileCode R) =
      reportCode (q t.z) (recordAt t S flex v π R))
include ok

local notation "R" => recordAt t S flex v π
local notation "C" => policy G t (Prod.fst (index t j))
local notation "F" => Adaptive.Policy.mask C
  (Adaptive.Policy.index C (Varying.positive q (Ticket.z t)) R)

theorem chosen_value :
    chosen u sess a (inputAt t j w) = maskBits F := by
  have init : u.initial (name q (inputAt t j w)) = List.ofFn (C).initial := by
    rw [name_value, u.initValue]
  have getRow (x : Transcript (User (m t.z))) (b : DagBound (q t.z) x.dag) :
      u.read (name q (inputAt t j w),reportCode (q t.z) x) = List.ofFn ((C).rows x) := by
    rw [name_value,u.readValue _ _ _ b]
  have hf := finish_value (M := m ∘ zAt) (Q := q ∘ zAt) (h := height q)
    (init := u.initial ∘ name q) (rows := fun y ↦ u.read (name q y.1,y.2))
    (run := run sess a) (inputAt t j w) (Varying.positive q t.z) (Nat.lt_succ_self _)
    C R init getRow ok (record_bound t S flex v π)
  unfold chosen
  dsimp only
  rw [hf]
  exact Prod.ext init rfl

theorem selected_value :
    selected u sess a (inputAt t j w) =
      profileCode (solve (Varying.positive q t.z)
        (fun c : Levels.Online.Code F (H t.z) ↦ R c.profile)).profile :=
  settled_value (M := m ∘ zAt) (Q := q ∘ zAt) (h := height q)
    («F» := chosen u sess a) (run := run sess a) (inputAt t j w) (Varying.positive q t.z) (Nat.lt_succ_self _)
    F R (chosen_value u sess a j ok) ok (record_bound t S flex v π)

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
