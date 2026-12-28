module

public import Proofs.BeeKEM.PPT.Frontier.HostMachine
public import Proofs.BeeKEM.PPT.Frontier.ClientShort

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

open IdealSecret (Bits)
variable {L : Nat → Nat} {p : Inputs S W m q r} {flex : Bool}
    {t : Ticket m q r L} {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)} {w : Word}

def format (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (flex : Bool) :=
  (historyHost W m q).format (channel S W m) q flex

variable (ok : Matches p flex t v R w) (b : Boxes p)
include ok

theorem Matches.boot :
    Host.boot p b flex (t.replay R w) =
      let fmt := format S W m q flex
      let a := (t.trialGame S (flavor S flex t.z) v R).init t.k ()
      (fmt.host t.z a.1 0 [] false, fmt.ready t.z t.k (toss t.a) (publicCode W t.z v.tags) a.2) := by
  dsimp only [Host.boot]
  rw [ok.cache b, ok.labels, emptyTable_value, show param (t.replay R w) = t.z from rfl]
  have pk := initPool_value W t.z R (Varying.positive q t.z) (S.fill t.z)
    (Select.Meter.load R v.side.1.1.1).value
    (Select.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value
  rw [pk]
  rfl

theorem Matches.execute (s : Public.State (User (m t.z)) (P t.z))
    (i : Nat) (log : List (Query (User (m t.z)))) (win : Bool) (req : Request (User (m t.z)))
    (lt : Public.boundary s.1 < q t.z + 2) :
    Host.execute p b flex (t.replay R w) (hostWord (stateCode W t.z (q t.z) s) i (logCode log) win)
        (requestCode req) =
      resultCode S W t.z (q t.z) (t.serve S (flavor S flex t.z) v R s req) := by
  dsimp only [Host.execute]
  rw [ok.cache b, ok.keys, ok.samples, ok.grid, hostWord, left_pair,
    show param (t.replay R w) = t.z from rfl, show window (t.replay R w) = t.k from rfl,
    show world (t.replay R w) = t.b from rfl,
    show (t.replay R w).2 = maskBits R from rfl]
  unfold Ticket.serve Ticket.trialGame Guarded.game
  dsimp only
  exact turn_value treeBuilder S W t.z R (Varying.positive q t.z) (S.fill t.z)
    (Select.Meter.load R v.side.1.1.1).value (Select.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value
    (cut (q t.z) t.b) (S.pad t.z) v.side.1.1.2
    (Select.Meter.grids (flavor S flex t.z) R t.j v.side.1.1.1 v.side.2 v.keys).value t.k s req lt

theorem Matches.call (s : Public.State (User (m t.z)) (P t.z))
    (i : Nat) (log : List (Query (User (m t.z)))) (win : Bool)
    (reach : t.reached S (flavor S flex t.z) v R s i log win)
    (len : log.length < q t.z + 1) (req : Request (User (m t.z))) :
    let fmt := format S W m q flex
    let a := t.serve S (flavor S flex t.z) v R s req
    (system p b flex).call ((t.replay R w, fmt.host t.z s i log win), fmt.request t.z req) =
      (fmt.host t.z a.state (i + req.cost) (log ++ [req.record a]) (win || a.autoWin),
        fmt.response t.z a.reply) := by
  have lt := (Ticket.reached_boundary reach).trans_lt (Nat.succ_lt_succ len)
  have flag : (t.serve S (flavor S flex t.z) v R s req).autoWin = false := by
    unfold Ticket.serve Ticket.trialGame Guarded.game
    dsimp only
    apply no_win
  exact (congrArg (advance (hostWord (stateCode W t.z (q t.z) s) i (logCode log) win)
    (requestCode req)) (ok.execute b s i log win req lt)).trans
      (advance_value S W t.z (q t.z) _ i log win req _ flag)

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
