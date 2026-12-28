module

public import Proofs.BeeKEM.PPT.Frontier.PorchBase
public import Proofs.BeeKEM.PPT.Frontier.PorchRead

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

namespace Porch

open Intake

open Phase.Private.Window
open Moving (size)

variable {P : Nat → Suite} {bits m q r s L h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r} {Y : Survey P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q
local notation "N" => size L H

local notation "rows₀" => rowCount q N r
local notation "rows₁" => rowCount q N (Extra.width r s)
local notation "R" => Layers.width rows₀ q
local notation "R₁" => Layers.width rows₁ q

def prepKey (u : Efficient S W Y) (v : Moving.Printed G) (b : Bool) (x : KeyInput) :=
  let y := pointer q r L (x.1.1.1,x.2)
  let g := (x.1.1,y.2)
  let j := slotAt q r L g
  let publicPart := openKey m q b (((x.1.1.1,j),x.1.2),x.2)
  let d := choose L u (g,publicPart,keysKey m (x.1.1.1,x.2))
  let mask := pickAt v (g,d)
  let next := shiftIndex q N s ((x.1.1.1,y.2),d)
  (y.1 && decide (reads m ((x.1.1.1,x.2),mask) = b),packKey ((mask,next),x.2))

def prepEnc (u : Efficient S W Y) (v : Moving.Printed G) (x : EncInput) :=
  let y := pointer q r L (x.1.1,x.2)
  let g := (x.1,y.2)
  let j := slotAt q r L g
  let d := choose L u (g,openEnc m q ((x.1.1,j),x.2),keysEnc m (x.1.1,x.2))
  let mask := pickAt v (g,d)
  let next := shiftIndex q N s ((x.1.1,y.2),d)
  (y.1,packEnc ((mask,next),x.2))

theorem prepKey_time (p : Inputs S W m q r) (u : Efficient S W Y) (v : Moving.Printed G) (b : Bool) :
    ComputableInPolyTime (prepKey u v b) keyEncoding resultEncoding := by
  let head := encProd (encProd encUnary encUnary) encBits
  have f := ComputableInPolyTime.fst head encBits
  have src := ComputableInPolyTime.snd head encBits
  have z := f.fst'.fst'
  have y := (pointer_time p v).comp (z.prod src)
  have g := f.fst'.prod y.snd'
  have j := (slotAt_time p v).comp g
  have w := (openKey_time p b).comp (((z.prod j).prod f.snd').prod src)
  have bank := (keysKey_time p).comp (z.prod src)
  have d := (choose_time p v u).comp (g.prod (w.prod bank))
  have mask := (pickAt_time p v).comp (g.prod d)
  have next := (shift_time p.size.queries (Moving.size_time p (Notice.layout p v.count))
    u.width).comp ((z.prod y.snd').prod d)
  have flag := (reads_time p).comp ((z.prod src).prod mask)
  exact (bool_and' y.fst' (flag.decide_eq' (.const b))).prod
    (packKey_time.comp ((mask.prod next).prod src))

theorem prepEnc_time (p : Inputs S W m q r) (u : Efficient S W Y) (v : Moving.Printed G) :
    ComputableInPolyTime (prepEnc u v) encEncoding resultEncoding := by
  let head := encProd encUnary encUnary
  have f := ComputableInPolyTime.fst head encBits
  have src := ComputableInPolyTime.snd head encBits
  have z := f.fst'
  have y := (pointer_time p v).comp (z.prod src)
  have g := f.prod y.snd'
  have j := (slotAt_time p v).comp g
  have w := (openEnc_time p).comp ((z.prod j).prod src)
  have bank := (keysEnc_time p).comp (z.prod src)
  have d := (choose_time p v u).comp (g.prod (w.prod bank))
  have mask := (pickAt_time p v).comp (g.prod d)
  have next := (shift_time p.size.queries (Moving.size_time p (Notice.layout p v.count))
    u.width).comp ((z.prod y.snd').prod d)
  exact y.fst'.prod (packEnc_time.comp ((mask.prod next).prod src))

end Porch

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
