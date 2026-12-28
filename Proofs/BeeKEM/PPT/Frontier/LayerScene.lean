module

public import Proofs.BeeKEM.PPT.Frontier.LayerData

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

theorem profile_replay (t : Seat m q r) (R : Levels.Profile (m t.z) (q t.z)) (w : Word) :
    profile (replay t R w) = profileCode R := unpack_pack _

open Host (param slot src reserve supplied)
namespace Scene

variable (ok : Scene p flex t v R w)
include ok

theorem draw :
    Host.draw (replay t R w) =
      pair (namesCode S W t.z v.side.1.1.1) (tapesCode p t.z v.side.1.1.1) :=
  ok.base.draw

theorem tape :
    reserve (replay t R w) = p.reserve.code t.z v.side := ok.base.tape

theorem offered :
    supplied flex (replay t R w) =
      pair (pathCode W t.z v.frames) (arr fun j ↦ List.ofFn (v.keys j)) :=
  ok.base.offered

theorem labels :
    Host.tags q flex (replay t R w) = if flex then publicCode W t.z v.tags else [] :=
  ok.base.labels

theorem samples :
    Host.samples (replay t R w) = samplesCode v.side.1.1.2 := ok.base.samples

theorem cache_eq (b : Boxes p) :
    cache p b flex (replay t R w) = cacheCode W t.z
      (Levels.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value := by
  have pk : left (src (replay t R w)) = publicCode W t.z v.pool := ok.base.pool
  simp only [cache, Host.names, Host.rows, ok.draw, ok.offered, left_pair, right_pair,
    profile_replay, show param (replay t R w) = t.z from rfl,
    show slot (replay t R w) = t.j.val from rfl, pk]
  refine (layerCache_value p b t.z R t.j v.side.1.1.1 v.pool v.frames (S.fill t.z)).trans ?_
  simp only [cacheCode, Levels.Meter.prepare, Levels.Meter.register_value, Cost.Path.table_value,
    Levels.Meter.cacheRow, Levels.Meter.cacheCell_value]

theorem wallet_eq :
    wallet m q (replay t R w) = bookCode S W t.z (Select.Meter.load R.leaves v.side.1.1.1).value := by
  rw [wallet, Host.names, ok.draw, left_pair, Select.Meter.load_value, profile_replay]
  exact loadBook_value S W t.z R.leaves _

theorem grid_eq :
    grid p flex (replay t R w) = gridCode (Levels.Meter.grids (flavor S flex t.z) R t.j
      v.side.1.1.1 v.side.2 (v.tags t.j) v.keys).value := by
  simp only [grid, Host.names, Host.rows, ok.draw, ok.offered, ok.tape, ok.tag, reserve_value,
    profile_replay, left_pair, right_pair, Levels.Meter.grids_value]
  exact layerGrid_value p flex t.z R t.j _ _ _ _

end Scene

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
