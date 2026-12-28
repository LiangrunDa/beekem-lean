module

public import Proofs.BeeKEM.PPT.Frontier.RepeatBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def depthBits (M h j : Nat) (v : Word) : Word :=
  bitTab (length h) fun l ↦ readBit v (M+1+(l+length h*j))

def depthAt (M h i j : Nat) (v : Word) : Nat :=
  if j = i then h else if j < i then min h (ofBits (depthBits M h j v)) else 0

def render (M Q h i : Nat) (v : Word) : ProfileCode :=
  let level := fun j ↦ depthAt M h i j v
  ((bitTab (M+1) (readBit v), bitTab (Q+1) fun j ↦ decide (0 < level j)),
    tab (Q+1) fun j ↦ unaryWord (level j))

theorem depthBits_value (j : Wide.Slot Q) (v : Bits (width M Q h)) :
    depthBits M h j.val (List.ofFn v) = List.ofFn (v ∘ place M h j) :=
  bitTab_value (fun l ↦ readBit_ofFn v (place M h j l))

theorem depthAt_value (i j : Wide.Slot Q) (v : Bits (width M Q h)) :
    depthAt M h i.val j.val (List.ofFn v) = (Replay.Mixed.encode i (seed M Q h v)).keep j := by
  rw [depthAt, depthBits_value j v, rank_word]
  simp only [Replay.Mixed.encode, Fin.ext_iff, seed, digit]
  rfl

theorem render_seed (i : Wide.Slot Q) (v : Bits (width M Q h)) :
    render M Q h i.val (List.ofFn v) = profileCode (Replay.Mixed.encode i (seed M Q h v)) := by
  refine Prod.ext (Prod.ext (bitTab_value ?_) (bitTab_value ?_)) (tab_eq ?_)
  · intro x
    exact readBit_ofFn v (head Q h x)
  · intro j
    exact congrArg (fun n ↦ decide (0 < n)) (depthAt_value i j v)
  · intro j
    exact congrArg unaryWord (depthAt_value i j v)

theorem render_value (M Q h : Nat) (i : Wide.Slot Q) (j : Fin (2 ^ width M Q h)) :
    render M Q h i.val (List.ofFn ((rank _).symm j)) = profileCode (sheet h i j) :=
  render_seed i ((rank _).symm j)

@[fun_prop] theorem length_time {h : A → Nat} (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ length (h a)) enc encUnary :=
  (unary_clog_const 2).comp (unary_add' hh (.const 1))

@[fun_prop] theorem width_time {M Q h : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ width (M a) (Q a) (h a)) enc encUnary :=
  unary_add' (unary_add' hm (.const 1)) (unary_mul' (unary_add' hq (.const 1)) (length_time hh))

@[fun_prop] theorem depthBits_time {M h j : A → Nat} {v : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ depthBits (M a) (h a) (j a) (v a)) enc encBits := by
  have par := ComputableInPolyTime.fst enc encUnary
  have l := ComputableInPolyTime.snd enc encUnary
  have n := length_time hh
  have off := unary_add' l ((unary_mul' n hj).comp par)
  have index := unary_add' ((unary_add' hm (.const 1)).comp par) off
  exact bitTab_time n (readBit_time.comp ((hv.comp par).prod index))

@[fun_prop] theorem depthAt_time {M h i j : A → Nat} {v : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ depthAt (M a) (h a) (i a) (j a) (v a)) enc encUnary := by
  have block := bitsToNat.comp (depthBits_time hm hh hj hv)
  exact (hj.decide_eq' hi).ite_decide hh
    ((unary_lt' hj hi).ite_decide (binary_min_unary' hh block) (.const 0))

@[fun_prop] theorem render_time {M Q h i : A → Nat} {v : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ render (M a) (Q a) (h a) (i a) (v a)) enc profileEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have user := readBit_time.comp ((hv.comp par).prod j)
  have level := depthAt_time (hm.comp par) (hh.comp par) (hi.comp par) j (hv.comp par)
  have n := unary_add' hq (.const 1)
  exact ((bitTab_time (unary_add' hm (.const 1)) user).prod
    (bitTab_time n (unary_lt' (.const 0) level))).prod (tab_time n (unaryWord_time level))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits
