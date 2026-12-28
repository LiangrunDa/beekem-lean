module

public import Proofs.BeeKEM.PPT.Frontier.RankBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Levels.Online
open IdealSecret (Bits)

variable {M Q : Nat} {A : Type} {enc : A ↪ Word}

def scoreAt (M offset : Nat) (v : Word) (x : Nat) : Nat :=
  ofBits (bitTab (span M) fun j ↦ readBit v (offset + (j + span M * x)))

def beforeCut (M offset : Nat) (v : Word) (a x : Nat) : Bool :=
  decide (a = M+1 ∨ scoreAt M offset v x < scoreAt M offset v (a % (M+1)))

def render (M Q i : Nat) (v : Word) (a b : Nat) : MaskCode :=
  (bitTab (M+1) (beforeCut M 0 v a), bitTab (Q+1) fun j ↦
    decide (j = i) || (decide (j < i) && beforeCut Q (size M) v b j))

theorem scoreAt_users (v : Bits (width M Q)) (x : User M) :
    scoreAt M 0 (List.ofFn v) x.val = (users M Q v x).val := by
  unfold scoreAt users split
  rw [← rank_word]
  apply congrArg ofBits
  apply bitTab_value
  intro j
  rw [Nat.zero_add]
  exact readBit_ofFn v ((finProdFinEquiv (x,j)).castAdd (size Q))

theorem scoreAt_rows (v : Bits (width M Q)) (x : Wide.Slot Q) :
    scoreAt Q (size M) (List.ofFn v) x.val = (rows M Q v x).val := by
  unfold scoreAt rows split
  rw [← rank_word]
  apply congrArg ofBits
  apply bitTab_value
  intro j
  exact readBit_ofFn v (Fin.natAdd (size M) (finProdFinEquiv (x,j)))

theorem beforeCut_iff {offset n : Nat} {v : Word} {u : User M → Fin n}
    (eq : ∀ x : User M, scoreAt M offset v x.val = (u x).val)
    (a : Fin (M+2)) (x : User M) :
    beforeCut M offset v a.val x.val = true ↔ x ∈ part u a := by
  rw [beforeCut, decide_eq_true_eq, part, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    eq x, ← eq ⟨a.val % (M+1), Nat.mod_lt _ (Nat.succ_pos _)⟩]

theorem render_value (i : Wide.Slot Q) (v : Bits (width M Q)) (a : Fin (M+2))
    (b : Fin (Q+2)) :
    render M Q i.val (List.ofFn v) a.val b.val = maskBits (mask i v a b) := by
  refine Prod.ext (bitTab_value ?_) (bitTab_value ?_)
  · intro x
    rw [Bool.eq_iff_iff, beforeCut_iff (scoreAt_users v) a x]
    simp only [mask, Cuts.mask, decide_eq_true_eq]
  · intro j
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beforeCut_iff (scoreAt_rows v) b j,
      mask, Cuts.mask, Fin.ext_iff, Fin.lt_def]

@[fun_prop] theorem span_time {M : A → Nat} (hm : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x ↦ span (M x)) enc encUnary := by
  have n := unary_add' hm (.const 1)
  exact (unary_clog_const 2).comp (unary_mul' (.const 2) (unary_mul' n n))

@[fun_prop] theorem size_time {M : A → Nat} (hm : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun x ↦ size (M x)) enc encUnary :=
  unary_mul' (unary_add' hm (.const 1)) (span_time hm)

@[fun_prop] theorem width_time {M Q : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary) :
    ComputableInPolyTime (fun x ↦ width (M x) (Q x)) enc encUnary :=
  unary_add' (size_time hm) (size_time hq)

@[fun_prop] theorem scoreAt_time {M offset : A → Nat} {v : A → Word} {x : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (ho : ComputableInPolyTime offset enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ scoreAt (M a) (offset a) (v a) (x a)) enc encNat := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have s := span_time hm
  have ix := unary_add' (ho.comp par) (unary_add' j ((unary_mul' s hx).comp par))
  exact bitsToNat.comp (bitTab_time s (readBit_time.comp ((hv.comp par).prod ix)))

@[fun_prop] theorem beforeCut_time {M offset : A → Nat} {v : A → Word} {a x : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (ho : ComputableInPolyTime offset enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) (ha : ComputableInPolyTime a enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun y ↦ beforeCut (M y) (offset y) (v y) (a y) (x y)) enc encBool := by
  have n := unary_add' hm (.const 1)
  exact decide_or (ha.decide_eq' n)
    (binary_lt' (scoreAt_time hm ho hv hx) (scoreAt_time hm ho hv (unary_mod' ha n)))

@[fun_prop] theorem render_time {M Q i : A → Nat} {v : A → Word} {a b : A → Nat}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hv : ComputableInPolyTime v enc encBits)
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x ↦ render (M x) (Q x) (i x) (v x) (a x) (b x)) enc maskEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have user := beforeCut_time (hm.comp par) (.const 0) (hv.comp par) (ha.comp par) j
  have row := beforeCut_time (hq.comp par) ((size_time hm).comp par) (hv.comp par) (hb.comp par) j
  have active := bool_or' (j.decide_eq' (hi.comp par)) (bool_and' (unary_lt' j (hi.comp par)) row)
  exact (bitTab_time (unary_add' hm (.const 1)) user).prod
    (bitTab_time (unary_add' hq (.const 1)) active)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Ranking
