module

public import Proofs.BeeKEM.PPT.Frontier.LayerTurnRotate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open TreeStack (size_unary)

private theorem same_call {P : Suite} {M Q h n : Nat} (R : Levels.Profile M Q) (hh : 0 < h)
    (fill : P.SK) (bk : Select.Book P) (side : Draw P M Q h) (C : Wide.Meter.Cache P M Q h)
    (limit : Nat) (t : Nat → Bits n) (value : Public.Root (User M) P → Bits n)
    (k : Nat) (s : Public.State (User M) P) (req : Request (User M))
    (other : (left (requestCode req)).length ≠ 3) :
    hostCall (Guarded.session R.leaves hh fill bk C limit t value) k s req =
      hostCall (session R hh fill bk side C limit t value) k s req := by
  have step : (Select.Meter.step R.leaves fill bk C hh k s req).value =
      (Levels.Meter.step R fill bk side C hh k s req).value := by
    cases req with
    | update u => exact (other (by rw [requestCode, left_pair, size_unary])).elim
    | create u xs => rcases s with ⟨_|g, used⟩ <;> cases xs <;> rfl
    | _ => rcases s with ⟨_|g, used⟩ <;> rfl
  simp only [hostCall, Guarded.session, session, step]

variable (B : Builder)

def turn (alg : Local) (box : Seal) (z M Q h limit k : Nat) (a : ProfileCode)
    (names rows cache fill bk pad samples grid st req : Word) : Word :=
  if (left req).length = 3 then
    if hasEvent (left st) then
      rotateOut B alg box z M Q h a names rows cache (right (left st)) (right st)
        (left (right req)).length
    else deniedOut st
  else Fields.turn B M Q h limit k a.1 cache fill bk pad samples grid st req

@[fun_prop] theorem turn_time {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}
    {z M Q h limit k : A → Nat} {a : A → ProfileCode}
    {names rows cache fill bk pad samples grid st req : A → Word}
    (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hlimit : ComputableInPolyTime limit enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hcache : ComputableInPolyTime cache enc encBits)
    (hfill : ComputableInPolyTime fill enc encBits) (hbk : ComputableInPolyTime bk enc encBits)
    (hpad : ComputableInPolyTime pad enc encBits)
    (hsamples : ComputableInPolyTime samples enc encBits)
    (hgrid : ComputableInPolyTime grid enc encBits) (hst : ComputableInPolyTime st enc encBits)
    (hreq : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun x ↦ turn B alg box (z x) (M x) (Q x) (h x) (limit x) (k x) (a x)
      (names x) (rows x) (cache x) (fill x) (bk x) (pad x) (samples x) (grid x) (st x) (req x))
      enc encBits := by
  have tag := length_bits.comp (left_time hreq)
  have u := length_bits.comp (left_time (right_time hreq))
  have active := left_time hst
  have rotate := rotateOut_time B time fast hz hM hQ hh ha hnames hrows hcache
    (right_time active) (right_time hst) u
  have other := Fields.turn_time B hM hQ hh hlimit hk ha.fst' hcache hfill hbk hpad
    hsamples hgrid hst hreq
  exact (tag.decide_eq' (.const 3)).ite_decide
    ((hasEvent_time active).ite rotate (deniedOut_time hst)) other

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q h : Nat}

theorem turn_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat)
    (R : Levels.Profile M Q) (hh : 0 < h) (fill : (P z).SK) (bk : Select.Book (P z))
    (side : Draw (P z) M Q h) (C : Wide.Meter.Cache (P z) M Q h) (limit : Nat)
    (pad : Bits (bits z)) (samples : Position.Prefix (Bits (bits z)) (Q+1))
    (grid : Plain.Grid (bits z) Q h) (k : Nat) (s : Public.State (User M) (P z))
    (req : Request (User M)) (lt : Public.boundary s.1 < Q+2) :
    turn B p.program b.encrypt z M Q h limit k (profileCode R) (namesCode S W z side)
        (tapesCode p z side) (cacheCode W z C) (message S z fill) (bookCode S W z bk)
        (List.ofFn pad) (samplesCode samples) (gridCode grid) (stateCode W z Q s) (requestCode req) =
      resultCode S W z Q (hostCall (session R hh fill bk side C limit
        (Position.extend samples pad) (Plain.read hh pad grid)) k s req) := by
  rw [turn]
  split
  · rename_i yes
    cases req <;> simp only [requestCode, left_pair, size_unary] at yes <;> try contradiction
    case update u =>
      rcases s with ⟨_|g,used⟩
      · rfl
      simp only [stateCode, requestCode, left_pair, right_pair, size_unary,
        hasEvent_code, Option.isSome_some, ite_true]
      rw [show right (maybeCode (groupCode W z Q) (some g)) = groupCode W z Q g from right_pair _ _]
      exact rotateOut_value B p b z R hh fill bk side C limit _ _ k g used u lt
  · rename_i other
    rw [← same_call R hh fill bk side C _ _ _ k s req other]
    exact Fields.turn_value B S W z R.leaves hh fill bk C limit pad samples grid k s req lt

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
