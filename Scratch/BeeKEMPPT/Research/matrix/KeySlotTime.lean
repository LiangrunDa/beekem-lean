import Scratch.BeeKEMPPT.Research.matrix.KeySlot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (part_time)

variable {A : Type} {e : A ↪ Word} {z n l b k i j r c : A → ℕ} {w f a u : A → Word}
    {C : Local}

theorem packWords_time {t : A → ℕ → ℕ → Word}
    (hn : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hk : ComputableInPolyTime k e encNat) (hu : ComputableInPolyTime u e encBits)
    (ht : ComputableInPolyTime (fun p : (A × ℕ) × ℕ ↦ t p.1.1 p.1.2 p.2)
      (encProd (encProd e encUnary) encUnary) encBits) :
    ComputableInPolyTime (fun x ↦ packWords (n x) (b x) (k x) (u x) (t x)) e encBits := by
  have h₀ := (binary_lt' (.const 0) hk).ite_decide (part_time hb (.const 0) hu)
    (ht.comp ((id'.prod (.const 0)).prod (.const 0)))
  have base := ComputableInPolyTime.fst e encUnary
  have slot := ComputableInPolyTime.snd e encUnary
  have next := unary_add' slot (.const 1)
  have extra := unary_add' ((unary_add' hn (.const 1)).comp base) slot
  have diag := (binary_lt' (unary_to_binary.comp next) (hk.comp base)).ite_decide
    (part_time (hb.comp base) next (hu.comp base)) (ht.comp ((base.prod next).prod next))
  have first := joinWords_time (f := fun x i ↦ headWord (b x) (k x) (u x) (t x) (i+1)) hn diag
  have head := ht.comp ((base.prod (.const 0)).prod next)
  have tail := (binary_lt' (unary_to_binary.comp extra) (hk.comp base)).ite_decide
    (part_time (hb.comp base) extra (hu.comp base)) (ht.comp ((base.prod next).prod (.const 0)))
  have last := joinWords_time (f := fun x ↦ tailWord (n x) (b x) (k x) (u x) (t x))
    hn (bitsZipWithInput Bool.xor head tail)
  exact bitsAppend (bitsAppend h₀ first) last

theorem exposed_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hf : ComputableInPolyTime f e encBits)
    (hw : ComputableInPolyTime w e encBits) (hc : ComputableInPolyTime c e encNat)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x ↦ exposed C (z x) (l x) (f x) (w x) (c x) (i x)) e encBits :=
  ((unary_to_binary.comp hi).decide_eq' hc).ite_decide hw
    (ht.pair.comp (hz.prod (part_time hl hi hf))).fst'

theorem cellWord_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hw : ComputableInPolyTime w e encBits) (hf : ComputableInPolyTime f e encBits)
    (ha : ComputableInPolyTime a e encBits) (hr : ComputableInPolyTime r e encNat)
    (hc : ComputableInPolyTime c e encNat) (hi : ComputableInPolyTime i e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime
      (fun x ↦ cellWord C (z x) (l x) (b x) (w x) (f x) (a x) (r x) (c x) (i x) (j x))
      e encBits := by
  have q := unpair_time.comp hw
  have v := unpair_time.comp q.fst'
  have aPub := exposed_time ht hz hl ha v.snd' hr hi
  have fPub := exposed_time ht hz hl hf v.fst' hc hj
  have fs := (ht.pair.comp (hz.prod (part_time hl hj hf))).snd'
  have aSec := (ht.pair.comp (hz.prod (part_time hl hi ha))).snd'
  have hit := ((unary_to_binary.comp hj).decide_eq' hc).ite_decide q.snd'
    (ht.share.comp (hz.prod (aPub.prod fs)))
  exact fixed_time hb (((unary_to_binary.comp hi).decide_eq' hr).ite_decide hit
    (ht.share.comp (hz.prod (fPub.prod aSec))))

theorem slotWords_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hk : ComputableInPolyTime k e encNat)
    (hw : ComputableInPolyTime w e encBits) (hf : ComputableInPolyTime f e encBits)
    (ha : ComputableInPolyTime a e encBits) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦
      slotWords C (z x) (n x) (l x) (b x) (k x) (w x) (f x) (a x) (u x)) e encBits := by
  have nk := unary_to_binary.comp hn
  have hit := binary_le' hk nk
  have row : ComputableInPolyTime (fun x ↦ leftIndex (n x) (k x)) e encNat :=
    hit.ite_decide hk (binary_sub' hk nk)
  have col : ComputableInPolyTime (fun x ↦ rightIndex (n x) (k x)) e encNat :=
    hit.ite_decide hk (.const 0)
  have x := unpair_time.comp (unpair_time.comp hw).fst'
  have base := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have count := unary_add' hn (.const 1)
  have foc := tab_time (f := fun y ↦ exposed C (z y) (l y) (f y)
    (unpair (unpair (w y)).1).1 (rightIndex (n y) (k y))) count
    (exposed_time ht (hz.comp base) (hl.comp base) (hf.comp base) (x.fst'.comp base)
      (col.comp base) i)
  have rcp := tab_time (f := fun y ↦ exposed C (z y) (l y) (a y)
    (unpair (unpair (w y)).1).2 (leftIndex (n y) (k y))) count
    (exposed_time ht (hz.comp base) (hl.comp base) (ha.comp base) (x.snd'.comp base)
      (row.comp base) i)
  have both := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have raw := base.comp both
  have candidates := packWords_time (t := fun y ↦ cellWord C (z y) (l y) (b y) (w y) (f y)
    (a y) (leftIndex (n y) (k y)) (rightIndex (n y) (k y))) hn hb hk hu
    (cellWord_time ht (hz.comp raw) (hl.comp raw) (hb.comp raw) (hw.comp raw)
      (hf.comp raw) (ha.comp raw) (row.comp raw) (col.comp raw) (i.comp both) j)
  exact frame_time.comp ((frame_time.comp (foc.prod rcp)).prod candidates)

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw
