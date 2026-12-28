module

public import Proofs.BeeKEM.PPT.Frontier.Turn
public import Proofs.BeeKEM.PPT.Frontier.WrapRead

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

def param (x : ReplayInput) := x.1.1.1.1.1
def window (x : ReplayInput) := x.1.1.1.1.2
def coins (x : ReplayInput) := x.1.1.1.2
def slot (x : ReplayInput) := slotId x.1
def world (x : ReplayInput) := x.1.1.2.2
def src (x : ReplayInput) := x.1.2

def reserve (x : ReplayInput) := left (right (src x))
def draw (x : ReplayInput) := left (left (left (reserve x)))
def names (x : ReplayInput) := left (draw x)
def rows (x : ReplayInput) := right (draw x)
def samples (x : ReplayInput) := right (left (left (reserve x)))
def supplied (flex : Bool) (x : ReplayInput) :=
  let tail := right (right (src x))
  if flex then right tail else tail

private def headEnc := encProd (encProd (encProd encUnary encUnary) encBits)
    (encProd (encProd encUnary encUnary) encBool)

theorem cell_time : ComputableInPolyTime (@Prod.fst CellInput MaskCode) replayEncoding cellEncoding :=
  ComputableInPolyTime.fst cellEncoding maskEncoding

theorem mask_time : ComputableInPolyTime (@Prod.snd CellInput MaskCode) replayEncoding maskEncoding :=
  ComputableInPolyTime.snd cellEncoding maskEncoding

private theorem header_time : ComputableInPolyTime (fun x : ReplayInput ↦ x.1.1)
    replayEncoding headEnc := (ComputableInPolyTime.fst headEnc encBits).comp cell_time

theorem param_time : ComputableInPolyTime param replayEncoding encUnary :=
  Checks.sizeInput.comp cell_time

theorem window_time : ComputableInPolyTime window replayEncoding encUnary := by
  exact header_time.fst'.fst'.snd'

theorem coins_time : ComputableInPolyTime coins replayEncoding encBits := header_time.fst'.snd'
theorem slot_time : ComputableInPolyTime slot replayEncoding encUnary := slotId_time.comp cell_time
theorem world_time : ComputableInPolyTime world replayEncoding encBool := header_time.snd'.snd'

theorem src_time : ComputableInPolyTime src replayEncoding encBits :=
  (ComputableInPolyTime.snd headEnc encBits).comp cell_time

theorem reserve_time : ComputableInPolyTime reserve replayEncoding encBits :=
  left_time (right_time src_time)

theorem draw_time : ComputableInPolyTime draw replayEncoding encBits :=
  left_time (left_time (left_time reserve_time))

theorem names_time : ComputableInPolyTime names replayEncoding encBits := left_time draw_time
theorem rows_time : ComputableInPolyTime rows replayEncoding encBits := right_time draw_time

theorem samples_time : ComputableInPolyTime samples replayEncoding encBits :=
  right_time (left_time (left_time reserve_time))

theorem supplied_time (flex : Bool) : ComputableInPolyTime (supplied flex) replayEncoding encBits := by
  have tail := right_time (right_time src_time)
  cases flex
  · exact tail
  · exact right_time tail

def tags (q : Nat → Nat) (flex : Bool) (x : ReplayInput) :=
  if flex then writeTab (q (param x)+1) (tagTable (rows x)) (slot x) (left (right (right (src x))))
  else []

variable (p : Inputs S W m q r) (b : Boxes p) (flex : Bool)

def cache (x : ReplayInput) : Word :=
  let z := param x
  makeCache p.program b.encrypt z (m z) (q z) (Varying.height q z) x.2 (slot x)
    (names x) (rows x) (left (src x)) (left (supplied flex x)) (message S z (S.fill z))

def keys (m q : Nat → Nat) (x : ReplayInput) : Word :=
  let z := param x
  loadBook (m z) (q z) (Varying.height q z) x.2 (names x)

def grid (x : ReplayInput) : Word :=
  let z := param x
  makeGrid p.program flex z (m z) (q z) (Varying.height q z) x.2 (slot x)
    (names x) (rows x) (right (reserve x)) (right (supplied flex x))

include p in
theorem tags_time : ComputableInPolyTime (tags q flex) replayEncoding encBits := by
  cases flex
  · exact .const []
  · exact writeTab_time (unary_add' (p.size.queries.comp param_time) (.const 1))
      (tagTable_time.comp rows_time) slot_time (left_time (right_time (right_time src_time)))

theorem cache_time : ComputableInPolyTime (cache p b flex) replayEncoding encBits :=
  makeCache_time p.good.time b.time param_time (p.size.members.comp param_time)
    (p.size.queries.comp param_time) (p.size.height.comp param_time) mask_time slot_time
    names_time rows_time (left_time src_time) (left_time (supplied_time flex))
    ((pad_time p.size p.good).comp param_time)

include p in
theorem keys_time : ComputableInPolyTime (keys m q) replayEncoding encBits :=
  loadBook_time (p.size.members.comp param_time) (p.size.queries.comp param_time)
    (p.size.height.comp param_time) mask_time names_time

theorem grid_time : ComputableInPolyTime (grid p flex) replayEncoding encBits :=
  makeGrid_time p.good.time flex param_time (p.size.members.comp param_time)
    (p.size.queries.comp param_time) (p.size.height.comp param_time) mask_time slot_time
    names_time rows_time (right_time reserve_time) (right_time (supplied_time flex))

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
