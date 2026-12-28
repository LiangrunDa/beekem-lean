module

public import Proofs.BeeKEM.PPT.Frontier.LayerMachine
public import Proofs.BeeKEM.PPT.Frontier.LayerBudget
public import Proofs.BeeKEM.PPT.Frontier.LayerLength
public import Proofs.BeeKEM.PPT.Frontier.LayerLogSize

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

open Host (param advance advance_value finish_value)
namespace Scene

variable (ok : Scene p flex t v R w) (b : Boxes p)
include ok

theorem boot_eq :
    boot p b flex (replay t R w) =
      let fmt := Host.format S W m q flex
      let a := (trialGame t S (flavor S flex t.z) v R).init t.k ()
      (fmt.host t.z a.1 0 [] false, fmt.ready t.z t.k (toss t.a) (publicCode W t.z v.tags) a.2) := by
  dsimp only [boot]
  rw [ok.cache_eq b, ok.labels, emptyTable_value, show param (replay t R w) = t.z from rfl]
  rw [initPool_value W t.z R.leaves (Varying.positive q t.z) (S.fill t.z)
    (Select.Meter.load R.leaves v.side.1.1.1).value
    (Levels.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value]
  rfl

theorem execute_eq (s : Public.State (User (m t.z)) (P t.z))
    (i : Nat) (log : List (Query (User (m t.z)))) (win : Bool) (req : Request (User (m t.z)))
    (lt : Public.boundary s.1 < q t.z + 2) :
    execute p b flex (replay t R w) (hostWord (stateCode W t.z (q t.z) s) i (logCode log) win)
        (requestCode req) =
      resultCode S W t.z (q t.z) (serve t S (flavor S flex t.z) v R s req) := by
  dsimp only [execute]
  rw [ok.cache_eq b, ok.wallet_eq, ok.samples, ok.grid_eq, hostWord, left_pair,
    Host.names, Host.rows, ok.draw, left_pair, right_pair, profile_replay]
  exact turn_value treeBuilder p b t.z R (Varying.positive q t.z) (S.fill t.z)
    (Select.Meter.load R.leaves v.side.1.1.1).value v.side.1.1.1
    (Levels.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value
    (FlexEnd.At.cut t.i t.b) (S.pad t.z) v.side.1.1.2
    (Levels.Meter.grids (flavor S flex t.z) R t.j v.side.1.1.1 v.side.2 (v.tags t.j) v.keys).value
    t.k s req lt

theorem call (s : Public.State (User (m t.z)) (P t.z))
    (i : Nat) (log : List (Query (User (m t.z)))) (win : Bool)
    (reach : reached t S (flavor S flex t.z) v R s i log win)
    (len : log.length < q t.z + 1) (req : Request (User (m t.z))) :
    let fmt := Host.format S W m q flex
    let a := serve t S (flavor S flex t.z) v R s req
    (system p b flex).call ((replay t R w, fmt.host t.z s i log win), fmt.request t.z req) =
      (fmt.host t.z a.state (i + req.cost) (log ++ [req.record a]) (win || a.autoWin),
        fmt.response t.z a.reply) := by
  have lt := (reached_boundary reach).trans_lt (Nat.succ_lt_succ len)
  have flag : (serve t S (flavor S flex t.z) v R s req).autoWin = false := by
    unfold serve trialGame game
    dsimp only
    apply no_win
  exact (congrArg (advance (hostWord (stateCode W t.z (q t.z) s) i (logCode log) win)
    (requestCode req)) (ok.execute_eq b s i log win req lt)).trans
      (advance_value S W t.z (q t.z) _ i log win req _ flag)

theorem size {s : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}
    (reach : reached t S (flavor S flex t.z) v R s i log win) (le : log.length ≤ q t.z+1) :
    (hostWord (stateCode W t.z (q t.z) s) i (logCode log) win).length ≤
      budget p b flex (replay t R w) := by
  have history := reached_ledger W (room p b flex (replay t R w))
    (by rw [← ok.cache_eq b]; exact Nat.le_add_right _ _) (ok.boxes_short b) reach le
  have data := reached_size reach le
  have cnt : (unaryWord i).length ≤ q t.z+1 := by rw [unaryWord_length]; exact data.2
  have flag : (flagCode win).length ≤ 1 := by cases win <;> decide
  exact pairBudget_le (pairBudget_le history (usedCode_length (Q := q t.z) s.2))
    (pairBudget_le cnt (pairBudget_le data.1 flag))

theorem serves {space : Nat → Nat} (poly : PolynomiallyBounded space)
    (bound : ∀ x, budget p b flex x ≤ space (replaySize x)) :
    Serves t S (flavor S flex t.z) v R W (Host.format S W m q flex) w
      ⟨system p b flex,system_time p b flex,space,poly⟩ := by
  refine ⟨rfl, ok.boot_eq b, ok.call b, ?_, ?_⟩
  · intro s i log win _ _ guess
    exact finish_value W t.z (q t.z) s i log win guess
  · intro s i log win prior len
    exact (ok.size b prior len).trans (bound _)

end Scene

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
