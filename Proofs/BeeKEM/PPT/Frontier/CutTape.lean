module

public import Proofs.BeeKEM.PPT.Frontier.CutTapeBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.CutTape

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {z : Nat}

theorem first_value (t : Tape q r z) : (first t).val = t.val / 2^extra q z := by
  unfold first Extra.unpack
  simp only [Nat.mod_eq_of_lt t.isLt]
  rfl

theorem position_value (t : Tape q r z) : position t = t.val % 2^extra q z := by
  unfold position Extra.unpack
  simp only [Nat.mod_eq_of_lt t.isLt]
  rfl

theorem toss_value (t : Tape q r z) : ofBits (toss t) = t.val := by
  rw [toss, rank_word, Equiv.apply_symm_apply]

theorem cut_value (b : Bool) (a d x : Nat) (t : Tape q r z) :
    cut q b (((z,a),(d,x)),toss t) =
      if d < position t + b.toNat then (PPT.window q (clipped q z a)).win z else 0 := by
  simp only [cut, toss_value t, position_value t]

theorem start_value (t : Tape q r z) : start q r (z,toss t) = toss (first t) := by
  simp only [start, toss_value t, ← first_value t, word_rank]
  rfl

theorem first_short (t : Tape q r z) : (toss (first t)).length ≤ (toss t).length := by
  simp only [toss, List.length_ofFn, width, Extra.width]
  exact Nat.le_add_right _ _

theorem cut_time (sz : Sizes S m q r) (b : Bool) :
    ComputableInPolyTime (cut q b) cutEncoding encUnary := by
  have self := ComputableInPolyTime.id' (encIn := cutEncoding)
  have z := self.fst'.fst'.fst'
  have a := self.fst'.fst'.snd'
  have d := self.fst'.snd'.fst'
  have base := binary_two_pow.comp ((extra_time sz).comp z)
  have pos := binary_mod' (bitsToNat.comp self.snd') base
  have before := binary_lt' (unary_to_binary.comp d) (binary_add' pos (.const b.toNat))
  have cap := unary_add' (sz.queries.comp z) (.const 2)
  have arg := unary_min.comp (a.prod cap)
  have win := unary_min.comp ((unary_max.comp ((ComputableInPolyTime.const 1).prod arg)).prod cap)
  exact before.ite_decide win (.const 0)

theorem start_time (sz : Sizes S m q r) :
    ComputableInPolyTime (start q r) (encProd encUnary encBits) encBits := by
  have z := ComputableInPolyTime.fst encUnary encBits
  have tape := ComputableInPolyTime.snd encUnary encBits
  have base := binary_two_pow.comp ((extra_time sz).comp z)
  have high := binary_div' (bitsToNat.comp tape) base
  exact Source.low_time.comp ((sz.privateBits.comp z).prod high)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.CutTape
