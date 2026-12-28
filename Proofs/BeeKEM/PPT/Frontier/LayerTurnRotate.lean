module

public import Proofs.BeeKEM.PPT.Frontier.LayerTurnCheck
public import Proofs.BeeKEM.PPT.Frontier.LayerPatch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Levels.Meter (input inspect_value patch_value)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q h : Nat} {A : Type} {enc : A ↪ Word} {alg : Local} {box : Seal}

def buildUpdate (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode)
    (names rows cache : Word) (op u : Nat) (t : Word) : Word :=
  let j := rowSlot Q op
  let msg := layerPatch alg box z M Q h a j names rows (left cache)
    (get (right cache) j) (treeSiblings h u t)
  clipPatch Q h op (treeDepth t) msg

theorem buildUpdate_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat)
    (R : Levels.Profile M Q) (hh : 0 < h) (fill : (P z).SK) (bk : Select.Book (P z))
    (side : Draw (P z) M Q h) (C : Wide.Meter.Cache (P z) M Q h)
    (op : Nat) (u : User M) (t : Tree (User M) (P z)) :
    buildUpdate p.program b.encrypt z M Q h (profileCode R) (namesCode S W z side)
        (tapesCode p z side) (cacheCode W z C) op u.val (treeCode W z t) =
      patchCode W z ((input R fill bk side C hh).patch u op t) := by
  simp only [buildUpdate, rowSlot_value, cacheCode, left_pair, right_pair, get_arr,
    treeSiblings_value, treeDepth_value, layerPatch_value p b z R hh, clipPatch_value]
  rfl

@[fun_prop] theorem buildUpdate_time {z M Q h op u : A → Nat} {a : A → ProfileCode}
    {names rows cache t : A → Word} (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hcache : ComputableInPolyTime cache enc encBits) (hop : ComputableInPolyTime op enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun x ↦ buildUpdate alg box (z x) (M x) (Q x) (h x) (a x)
      (names x) (rows x) (cache x) (op x) (u x) (t x)) enc encBits := by
  have j := rowSlot_time hQ hop
  have path := layerPatch_time time fast hz hM hQ hh ha j hnames hrows (left_time hcache)
    (get_time (right_time hcache) j) (treeSiblings_time hh hu ht)
  exact clipPatch_time hQ hh hop (treeDepth_time ht) path

variable (B : Builder)

def rotateOut (alg : Local) (box : Seal) (z M Q h : Nat) (a : ProfileCode)
    (names rows cache g used : Word) (u : Nat) : Word :=
  let t := userTree B g u
  if treeMember u t then
    let op := eventId g
    let path := buildUpdate alg box z M Q h a names rows cache op u t
    let ok := checkUpdate M Q h a cache op path
    submit M Q g used u (updateMsg u path (treeDirect u t)) ok
  else deniedOut (pair (present g) used)

theorem rotateOut_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat)
    (R : Levels.Profile M Q) (hh : 0 < h) (fill : (P z).SK) (bk : Select.Book (P z))
    (side : Draw (P z) M Q h) (C : Wide.Meter.Cache (P z) M Q h)
    (limit : Nat) (t : Nat → Bits (bits z)) (value : Public.Root (User M) (P z) → Bits (bits z))
    (k : Nat) (g : Public.Group (User M) (P z)) (used : Finset (User M × Nat))
    (u : User M) (lt : g.rank < Q+2) :
    rotateOut B p.program b.encrypt z M Q h (profileCode R) (namesCode S W z side)
        (tapesCode p z side) (cacheCode W z C) (groupCode W z Q g) (usedCode Q used) u.val =
      resultCode S W z Q (hostCall (session R hh fill bk side C limit t value) k
        (some g,used) (.update u)) := by
  simp only [rotateOut, userTree_value B W z Q g lt.le, treeMember_value, eventId_value,
    buildUpdate_value p b z R hh fill bk side C, checkUpdate_value, treeDirect_value, hostCall,
    session, Levels.Meter.step]
  split
  · simp only [inspect_value, patch_value, Varying.Meter.reply]
    let path := (input R fill bk side C hh).patch u g.rank (g.tree u)
    exact submit_value S W z Q g lt used u (.update u path ((g.tree u).direct u))
      (Levels.Gate.inspect (Levels.check R C.book) g.rank path)
  · rfl

@[fun_prop] theorem rotateOut_time {z M Q h u : A → Nat} {a : A → ProfileCode}
    {names rows cache g used : A → Word} (time : LocalTime alg) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (ha : ComputableInPolyTime a enc profileEncoding)
    (hnames : ComputableInPolyTime names enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hcache : ComputableInPolyTime cache enc encBits) (hg : ComputableInPolyTime g enc encBits)
    (hused : ComputableInPolyTime used enc encBits) (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime (fun x ↦ rotateOut B alg box (z x) (M x) (Q x) (h x) (a x)
      (names x) (rows x) (cache x) (g x) (used x) (u x)) enc encBits := by
  have t := userTree_time B hg hu
  have op := eventId_time hg
  have path := buildUpdate_time time fast hz hM hQ hh ha hnames hrows hcache op hu t
  have ok := checkUpdate_time hM hQ hh ha hcache op path
  have msg := updateMsg_time hu path (treeDirect_time hu t)
  exact (treeMember_time hu t).ite (submit_time hM hQ hg hused hu msg ok)
    (deniedOut_time (pair_time (present_time hg) hused))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
