module

public import Proofs.BeeKEM.PPT.Frontier.LayerHost
public import Proofs.BeeKEM.PPT.Frontier.LayerJudge
public import Proofs.BeeKEM.PPT.Frontier.LayerDriver
public import Proofs.BeeKEM.PPT.Frontier.LayerIndex

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

variable {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {flex : Bool}
    {t : Seat m q r} {v : t.Scene P bits} {R : Levels.Profile (m t.z) (q t.z)} {w : Word}
variable {L : Nat → Nat} {G : Plans m q (Varying.height q) L r}

def prepareCell (u : Printed G) (x : Cell) : ReplayInput :=
  ((((x.1.1.1),(x.1.1.2,x.2.1.1),x.2.1.2),x.2.2),packProfile (u.entry x.1))

theorem prepareCell_time (u : Printed G) :
    ComputableInPolyTime (prepareCell u) cellEnc replayEncoding := by
  have a := ComputableInPolyTime.fst (encProd cardEncoding encUnary)
    (encProd (encProd encUnary encBool) encBits)
  have y := ComputableInPolyTime.snd (encProd cardEncoding encUnary)
    (encProd (encProd encUnary encBool) encBits)
  have addr := a.fst'.fst'.prod ((a.fst'.snd'.prod y.fst'.fst').prod y.fst'.snd')
  exact (addr.prod y.snd').prod (packProfile_time.comp (u.fast.comp a))

def decideCell (u : Printed G) (run : Session replayEncoding encBits) (a : Driver) (x : Cell) :=
  grade u (x.1,run.apply (wrapDriver false a) (prepareCell u x))

theorem decideCell_time (u : Printed G) (run : Session replayEncoding encBits)
    {a : Driver} (time : a.Time) :
    ComputableInPolyTime (decideCell u run a) cellEnc encBool :=
  (grade_time u).comp ((ComputableInPolyTime.fst (encProd cardEncoding encUnary)
    (encProd (encProd encUnary encBool) encBits)).prod
      ((run.poly _ (wrapDriver_time false time)).comp (prepareCell_time u)))

abbrev layer (G : Plans m q (Varying.height q) L r) (t : Seat m q r) (a : Fin (L t.z)) :=
  ((G t.z t.k).groups t.a t.i).profile a

def address (t : Seat m q r) (a : Fin (L t.z)) (w : Word) : Cell :=
  ((card t,a.val),(t.j.val,t.b),w)

theorem prepareCell_value (u : Printed G) (t : Seat m q r) (a : Fin (L t.z)) (w : Word) :
    prepareCell u (address t a w) = replay t (layer G t a) w := by
  dsimp only [prepareCell, address]
  rw [u.correct]
  rfl

variable {srv : Server} {D : Driver} {bound limit : Nat → Nat} {coef deg : Nat}
    {e : σ t.z → Word} {π : t.PolicyCode P bits σ}

theorem decideCell_value (u : Printed G) (a : Fin (L t.z))
    (ok : Serves t S (flavor S flex t.z) v (layer G t a) W (Host.format S W m q flex) w srv)
    (budget : srv.Budget bound limit coef deg)
    (acts : Acts D (π v.tags).value ((channel S W m).request t.z)
      (t.login W (channel S W m) flex v) ((channel S W m).response t.z) e (q t.z + 1) bound) :
    decideCell u (srv.session coef deg) D (address t a w) =
      let R := layer G t a
      let x := v.side.1.1.1
      Select.judge ((G t.z t.k).groups t.a t.i).part t.k t.i a
        (Levels.Meter.trace R (Varying.positive q t.z) (S.fill t.z) t.k (S.pad t.z) t.i t.b v.side
          (Levels.rebuild R t.j x v.pool v.frames) (Select.book R.leaves x)
          (Levels.render R (Varying.positive q t.z) (S.fill t.z) t.j v.pool x v.frames)
          (Actor.select π v.tags)
          (Levels.blend (flavor S flex t.z) R x v.side.2 t.j (v.tags t.j) v.keys)) := by
  have eq := Serves.result (π := π) (hd := historyHost W m q)
    (ch := channel S W m) (flex := flex) ok budget channel_standard acts
  change _ = reportCode (q t.z) _ at eq
  have dag : DagBound (q t.z) (report t S (flavor S flex t.z) v (layer G t a) π).dag := by
    obtain ⟨s,i,log,win,guess,h,le,tr⟩ :=
      report_reached t S (flavor S flex t.z) v (layer G t a) π
    rw [tr]
    exact reached_bound h le
  rw [decideCell, prepareCell_value, eq]
  dsimp only [address]
  rw [grade_value u t a _ dag, report, trialGame, Ticket.runActor, run_eq, Guarded.select_mode]
  rfl

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
