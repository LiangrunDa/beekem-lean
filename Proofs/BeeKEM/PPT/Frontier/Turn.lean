module

public import Proofs.BeeKEM.PPT.Frontier.Compromise
public import Proofs.BeeKEM.PPT.Frontier.Fetch
public import Proofs.BeeKEM.PPT.Frontier.Rotate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open IdealSecret (Bits)
open Select.Meter (input)
open TreeStack (size_unary)

def reqCost (tag : Nat) := if tag = 4 then 1 else 0

theorem reqCost_value (req : Request (User M)) :
    reqCost (left (requestCode req)).length = req.cost := by
  cases req <;> simp only [requestCode, left_pair, size_unary] <;> rfl

variable (B : Builder)

def onGroup (M Q h : Nat) (a : MaskCode) (cache st : Word) (tag u : Nat) (p y : Word) :=
  if hasEvent (left st) then
    let g := right (left st)
    let used := right st
    if tag = 1 then inviteOut B M Q (initPool M cache) g used u p.length
    else if tag = 2 then removeOut B M Q g used u p.length
    else if tag = 3 then rotateOut B M Q h a cache g used u
    else deliverOut B M Q g used u p y.length
  else deniedOut st

def turn (M Q h limit k : Nat) (a : MaskCode) (cache fill bk pad samples grid st req : Word) :=
  let tag := (left req).length
  let u := (left (right req)).length
  let p := left (right (right req))
  let y := right (right (right req))
  if tag = 0 then createOut M Q (initPool M cache) st u p
  else if tag = 5 then compromiseOut B (initPool M cache) fill bk k st u
  else if tag = 4 ∨ tag = 6 then
    fetchOut B M Q h limit (reqCost tag) pad samples grid st u p
  else onGroup B M Q h a cache st tag u p y

@[fun_prop] theorem reqCost_time {tag : A → Nat}
    (htag : ComputableInPolyTime tag enc encUnary) :
    ComputableInPolyTime (fun arg ↦ reqCost (tag arg)) enc encUnary := (htag.decide_eq' (.const 4)).ite_decide (.const 1) (.const 0)

@[fun_prop] theorem onGroup_time {m q h tag u : A → Nat} {a : A → MaskCode}
    {cache st p y : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hcache : ComputableInPolyTime cache enc encBits) (hst : ComputableInPolyTime st enc encBits)
    (htag : ComputableInPolyTime tag enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hp : ComputableInPolyTime p enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun arg ↦ onGroup B (m arg) (q arg) (h arg) (a arg) (cache arg) (st arg)
    (tag arg) (u arg) (p arg) (y arg)) enc encBits := by
  have g := right_time (left_time hst)
  have used := right_time hst
  have invite := inviteOut_time B hm hq (initPool_time hm hcache) g used hu (length_bits.comp hp)
  have remove := removeOut_time B hm hq g used hu (length_bits.comp hp)
  have rotate := rotateOut_time B hm hq hh ha hcache g used hu
  have deliver := deliverOut_time B hm hq g used hu hp (length_bits.comp hy)
  have last := (htag.decide_eq' (.const 3)).ite_decide rotate deliver
  have next := (htag.decide_eq' (.const 2)).ite_decide remove last
  exact (hasEvent_time (left_time hst)).ite ((htag.decide_eq' (.const 1)).ite_decide invite next)
    (deniedOut_time hst)

@[fun_prop] theorem turn_time {m q h limit k : A → Nat} {a : A → MaskCode}
    {cache fill bk pad samples grid st req : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hlimit : ComputableInPolyTime limit enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hcache : ComputableInPolyTime cache enc encBits)
    (hfill : ComputableInPolyTime fill enc encBits) (hbk : ComputableInPolyTime bk enc encBits)
    (hpad : ComputableInPolyTime pad enc encBits)
    (hsamples : ComputableInPolyTime samples enc encBits)
    (hgrid : ComputableInPolyTime grid enc encBits) (hst : ComputableInPolyTime st enc encBits)
    (hreq : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun arg ↦ turn B (m arg) (q arg) (h arg) (limit arg) (k arg) (a arg)
    (cache arg) (fill arg) (bk arg) (pad arg) (samples arg) (grid arg) (st arg) (req arg)
     ) enc encBits := by
  have tag := length_bits.comp (left_time hreq)
  have u := length_bits.comp (left_time (right_time hreq))
  have p := left_time (right_time (right_time hreq))
  have y := right_time (right_time (right_time hreq))
  have pki := initPool_time hm hcache
  have create := createOut_time hm hq pki hst u p
  have snap := compromiseOut_time B pki hfill hbk hk hst u
  have read := fetchOut_time B hm hq hh hlimit (reqCost_time tag) hpad hsamples hgrid hst u p
  have other := onGroup_time B hm hq hh ha hcache hst tag u p y
  have test := decide_or (tag.decide_eq' (.const 4)) (tag.decide_eq' (.const 6))
  exact (tag.decide_eq' (.const 0)).ite_decide create
    ((tag.decide_eq' (.const 5)).ite_decide snap (test.ite_decide read other))

theorem turn_value (S : Setup P bits) (W : Wire P) (z : Nat)
    {h : Nat} (R : Mask M Q) (hh : 0 < h) (fill : (P z).SK) (bk : Select.Book (P z))
    (C : Wide.Meter.Cache (P z) M Q h) (limit : Nat) (pad : Bits (bits z))
    (samples : Position.Prefix (Bits (bits z)) (Q+1)) (grid : Plain.Grid (bits z) Q h)
    (k : Nat) (s : Public.State (User M) (P z)) (req : Request (User M))
    (lt : Public.boundary s.1 < Q+2) :
    turn B M Q h limit k (maskBits R) (cacheCode W z C) (message S z fill) (bookCode S W z bk)
        (List.ofFn pad) (samplesCode samples) (gridCode grid) (stateCode W z Q s) (requestCode req) =
      resultCode S W z Q (hostCall (Guarded.session R hh fill bk C limit
        (Position.extend samples pad) (Plain.read hh pad grid)) k s req) := by
  cases req <;> simp only [turn, requestCode, left_pair, right_pair, size_unary,
    initPool_value W z R hh fill bk C]
  case create u xs =>
    exact createOut_value S W z Q (input R fill bk C hh) k s.2 u s.1 xs
  case compromise x =>
    exact compromiseOut_value B S W z Q fill bk R hh C limit _ _ k s x lt.le
  case challenge u c =>
    exact fetchOut_value B S W z Q hh limit pad samples grid s u c (.challenge u c) lt.le
  case reveal u c =>
    exact fetchOut_value B S W z Q hh limit pad samples grid s u c (.reveal u c) lt.le
  all_goals
    rcases s with ⟨_|g,used⟩
    · rfl
    change g.rank < Q+2 at lt
    simp only [onGroup, size_unary, stateCode, left_pair, right_pair, hasEvent_code, Option.isSome_some,
      ite_true, initPool_value W z R hh fill bk C]
    rw [show right (maybeCode (groupCode W z Q) (some g)) = groupCode W z Q g from right_pair _ _]
  case add u x => exact inviteOut_value B S W z Q (input R fill bk C hh) k g lt used u x
  case remove u x => exact removeOut_value B S W z Q (input R fill bk C hh) k g lt used u x
  case update u => exact rotateOut_value B S W z R hh fill bk C limit _ _ k g used u lt
  case deliver u c x => exact deliverOut_value B W z Q g x S lt.le used u c

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
