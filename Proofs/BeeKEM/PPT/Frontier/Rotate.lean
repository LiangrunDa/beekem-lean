module

public import Proofs.BeeKEM.PPT.Frontier.Membership

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open IdealSecret (Bits)
open Select.Meter (input inspect_value patch_value)

variable (B : Builder)

def rotateOut (M Q h : Nat) (a : MaskCode) (cache g used : Word) (u : Nat) : Word :=
  let t := userTree B g u
  if treeMember u t then
    let op := eventId g
    let path := buildUpdate M Q h a cache op u t
    let ok := checkUpdate M Q h a cache op path
    submit M Q g used u (updateMsg u path (treeDirect u t)) ok
  else deniedOut (pair (present g) used)

theorem rotateOut_value (S : Setup P bits) (W : Wire P) (z : Nat)
    {h : Nat} (R : Mask M Q) (hh : 0 < h) (fill : (P z).SK) (bk : Select.Book (P z))
    (C : Wide.Meter.Cache (P z) M Q h) (limit : Nat) (t : Nat → Bits (bits z))
    (value : Public.Root (User M) (P z) → Bits (bits z)) (k : Nat)
    (g : Public.Group (User M) (P z)) (used : Finset (User M × Nat))
    (u : User M) (lt : g.rank < Q+2) :
    rotateOut B M Q h (maskBits R) (cacheCode W z C) (groupCode W z Q g)
        (usedCode Q used) u.val =
      resultCode S W z Q (hostCall (Guarded.session R hh fill bk C limit t value) k
        (some g,used) (.update u)) := by
  simp only [rotateOut, userTree_value B W z Q g lt.le, treeMember_value, eventId_value,
    buildUpdate_value W z R hh fill bk C, checkUpdate_value, treeDirect_value, hostCall,
    Guarded.session, Select.Meter.step]
  split
  · simp only [inspect_value, patch_value, Varying.Meter.reply]
    let path := (input R fill bk C hh).patch u g.rank (g.tree u)
    exact submit_value S W z Q g lt used u (.update u path ((g.tree u).direct u))
      (Gate.inspect (Select.check R C.book) g.rank path)
  · rfl

@[fun_prop] theorem rotateOut_time {m q h u : A → Nat} {a : A → MaskCode}
    {cache g used : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (ha : ComputableInPolyTime a enc maskEncoding)
    (hcache : ComputableInPolyTime cache enc encBits) (hg : ComputableInPolyTime g enc encBits)
    (hused : ComputableInPolyTime used enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun arg ↦ rotateOut B (m arg) (q arg) (h arg) (a arg) (cache arg) (g arg)
    (used arg) (u arg)) enc encBits := by
  have t := userTree_time B hg hu
  have op := eventId_time hg
  have path := buildUpdate_time hm hq hh ha hcache op hu t
  have ok := checkUpdate_time hm hq hh ha hcache op path
  have msg := updateMsg_time hu path (treeDirect_time hu t)
  exact (treeMember_time hu t).ite (submit_time hm hq hg hused hu msg ok)
    (deniedOut_time (pair_time (present_time hg) hused))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
