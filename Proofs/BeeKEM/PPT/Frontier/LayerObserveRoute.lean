module

public import Proofs.BeeKEM.PPT.Frontier.LayerObserveBase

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

abbrev Locator := (Nat × Nat) × Nat → Nat × Nat

def Fast (g : Locator) :=
  ComputableInPolyTime g (encProd (encProd encUnary encUnary) encNat) (encProd encUnary encUnary)

def patch (side : Bool) (M Q h : Nat) (loc : Nat × Nat) (w : Word) : Word :=
  if side then layerSide M Q h loc.1 loc.2 w
  else pair (layerLocal M Q h loc.1 loc.2 (left w)) (right w)

theorem patch_time (side : Bool) {M Q h : A → Nat} {loc : A → Nat × Nat} {w : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary)
    (hl : ComputableInPolyTime loc enc (encProd encUnary encUnary))
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a ↦ patch side (M a) (Q a) (h a) (loc a) (w a)) enc encBits := by
  cases side with
  | false =>
    exact pair_time (layerLocal_time hm hq hh hl.fst' hl.snd' (left_time hw)) (right_time hw)
  | true => exact layerSide_time hm hq hh hl.fst' hl.snd' hw

def step (m q L : Nat → Nat) (g : Locator) (side : Bool) (f : Step) : Step := fun x ↦
  let z := x.1.1.1
  let a := left x.2
  let sel := selectLayer (width L q) (Varying.height q) (z,a)
  if sel.1 then
    let loc := g (x.1.1,sel.2.1)
    let w := patch side (m z) (q z) (Varying.height q z) loc (right x.2)
    if sel.2.2.2 < loc.2 then f (x.1,pair a w) else Flex.Machine.answer sel.2.2.1 false
  else false

def first (m q L : Nat → Nat) (g : Locator) (f : First) : First := fun x ↦
  let z := x.1.1
  let a := left x.2
  let sel := selectLayer (width L q) (Varying.height q) (z,a)
  if sel.1 then
    let loc := g (x.1,sel.2.1)
    let w := patch false (m z) (q z) (Varying.height q z) loc (right x.2)
    f (x.1,pair a w)
  else f x

variable {g : Locator}

theorem step_time (sz : Sizes S m q r) (pos : ComputableInPolyTime (width L q) encUnary encNat)
    (hg : Fast g) (side : Bool) {f : Step} (hf : StepTime f) :
    StepTime (step m q L g side f) := by
  let ps := encProd encUnary encUnary
  let part := encProd ps encBits
  have head := ComputableInPolyTime.fst part encBits
  have body := ComputableInPolyTime.snd part encBits
  have params := (ComputableInPolyTime.fst ps encBits).comp head
  have z := (ComputableInPolyTime.fst encUnary encUnary).comp params
  have sel := (selectLayer_time pos sz.height).comp (z.prod (left_time body))
  unfold Fast at hg
  have place := hg.comp (params.prod sel.snd'.fst')
  have w := patch_time side (sz.members.comp z) (sz.queries.comp z) (sz.height.comp z)
    place (right_time body)
  unfold StepTime at hf
  have old := hf.comp (head.prod (pair_time (left_time body) w))
  have inside := unary_lt' sel.snd'.snd'.snd' place.snd'
  exact sel.fst'.ite (inside.ite_decide old (sel.snd'.snd'.fst'.ite (.const false) (.const true)))
    (.const false)

theorem first_time (sz : Sizes S m q r) (pos : ComputableInPolyTime (width L q) encUnary encNat)
    (hg : Fast g) {f : First} (hf : FirstTime f) :
    FirstTime (first m q L g f) := by
  let ps := encProd encUnary encUnary
  have head := ComputableInPolyTime.fst ps encBits
  have body := ComputableInPolyTime.snd ps encBits
  have z := (ComputableInPolyTime.fst encUnary encUnary).comp head
  have sel := (selectLayer_time pos sz.height).comp (z.prod (left_time body))
  unfold Fast at hg
  have place := hg.comp (head.prod sel.snd'.fst')
  have w := patch_time false (sz.members.comp z) (sz.queries.comp z) (sz.height.comp z)
    place (right_time body)
  unfold FirstTime at hf
  exact sel.fst'.ite (hf.comp (head.prod (pair_time (left_time body) w))) hf

variable {z k j d : Nat} {a : Address} {t : Target (width L q z) (Varying.height q z)}

theorem step_miss (miss : target (width L q z) (Varying.height q z) a = none)
    (side : Bool) (f : Step) (e s : Word) :
    step m q L g side f (((z,k),e),pair (address a) s) = false := by
  simp only [step, left_pair]
  rw [show address a = frame (encNat a.1, encNat a.2) from rfl, selectLayer_none miss]
  rfl

theorem first_miss (miss : target (width L q z) (Varying.height q z) a = none)
    (f : First) (s : Word) :
    first m q L g f ((z,k),pair (address a) s) = f ((z,k),pair (address a) s) := by
  simp only [first, left_pair]
  rw [show address a = frame (encNat a.1, encNat a.2) from rfl, selectLayer_none miss]
  rfl

theorem step_hit (hit : target (width L q z) (Varying.height q z) a = some t)
    (loc : g ((z,k),t.index.val) = (j,d)) (side : Bool) (f : Step) (e s : Word) :
    step m q L g side f (((z,k),e),pair (address a) s) =
      if t.layer.val < d then f (((z,k),e),pair (address a)
        (patch side (m z) (q z) (Varying.height q z) (j,d) s)) else Flex.Machine.answer t.branch false := by
  simp only [step, left_pair, right_pair]
  rw [show address a = frame (encNat a.1, encNat a.2) from rfl, selectLayer_some hit]
  simp only [ite_true, loc]

theorem first_hit (hit : target (width L q z) (Varying.height q z) a = some t)
    (loc : g ((z,k),t.index.val) = (j,d)) (f : First) (s : Word) :
    first m q L g f ((z,k),pair (address a) s) = f ((z,k),pair (address a)
      (patch false (m z) (q z) (Varying.height q z) (j,d) s)) := by
  simp only [first, left_pair, right_pair]
  rw [show address a = frame (encNat a.1, encNat a.2) from rfl, selectLayer_some hit]
  simp only [ite_true, loc]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
