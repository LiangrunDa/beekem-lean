module

public import Proofs.BeeKEM.PPT.Frontier.LayerObserveRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Levels.Meter
open AllowedTargets (combine)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Flex.Machine (Address Target target)
open Levels (Groups)

local notation "H" => Varying.height q
local notation "R" => width L q
local notation "N" => sizes m q (Varying.height q)

def RawSheet.cells (D : RawSheets P bits m q H L) : RawPlans P bits m q R :=
  fun z k ↦ combine (D z k).cell

def FlexSheet.cells (D : FlexSheets P bits m q H L) : FlexPlans P bits m q R :=
  fun z k ↦ combine (D z k).cell

variable (p : Inputs S W m q r) (z : Nat) (loc : Place (m z) (q z))

theorem patch_raw (s : Groups.RawTape (P z) (bits z) (m z) (q z) (H z)) (pub : Word) :
    patch false (m z) (q z) (H z) (loc.2.val,loc.1.keep loc.2)
      (pair (seeds p z (p.reserve.code z) s) pub) =
    pair (seeds p z (p.reserve.code z) (localize loc s).value) pub := by
  simp only [patch, Bool.false_eq_true, ite_false, left_pair, right_pair, localize_value,
    Levels.Meter.source, layerSeeds_value]

theorem patch_flex (s : Groups.FlexTape (P z) (bits z) (m z) (q z) (H z)) (pub : Word) :
    patch false (m z) (q z) (H z) (loc.2.val,loc.1.keep loc.2)
      (pair (tags p z (p.reserve.code z) s) pub) =
    pair (tags p z (p.reserve.code z) (localize loc s).value) pub := by
  simp only [patch, Bool.false_eq_true, ite_false, left_pair, right_pair, localize_value,
    Levels.Meter.source, layerTags_value]

theorem patch_root (s : Groups.RootTape (P z) (bits z) (m z) (q z) (H z)) :
    patch true (m z) (q z) (H z) (loc.2.val,loc.1.keep loc.2)
      (exposed p z (p.reserve.code z) s) =
    exposed p z (p.reserve.code z) (localRoot loc s).value := by
  simp only [patch, ite_true, localRoot_value, Levels.Meter.source, layerSide_value]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
