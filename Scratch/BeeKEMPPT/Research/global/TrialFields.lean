import Scratch.BeeKEMPPT.Research.global.TrialMean

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

open IdealSecret Live PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Original (Trials)
open Record.Machine (vector_part)
open KeyLaw (split_left split_right)

abbrev Data := (Word × Word) × (Word × Word) × (Word × Word) × Word
abbrev code : Data ↪ Word :=
  let pair := encProd encBits encBits
  encProd pair (encProd pair (encProd pair encBits))

def fetch (n q h b l c r : ℕ) (ω : Word) (i j x : ℕ) : Data :=
  let u := ω.drop r
  let t := u.take (drawWidth n q h b l c)
  let slot := part (rowWidth n h b l c) i (t.drop (n*l))
  let pair := slot.take (l+l)
  let extra := part (extraWidth n b c) j (slot.drop (l+l))
  ((ω.take r,part l x (t.take (n*l))), (pair.take l,pair.drop l),
    (part b x (extra.take (n*b)),part c x (extra.drop (n*b))),
    part b i (u.drop (drawWidth n q h b l c)))

variable {m q h b l c r : ℕ}

def fields (a : Bits r) (w : Trials m q h b l c) (i : Wide.Slot q) (j : Fin h)
    (x : Wide.Index m q h) : Data :=
  ((List.ofFn a,List.ofFn (w.1.1 ((Wide.code m q h).symm x))),
    (List.ofFn (w.1.2 i).1.1,List.ofFn (w.1.2 i).1.2),
    (List.ofFn (((w.1.2 i).2 j).1 x),List.ofFn (((w.1.2 i).2 j).2 x)),
    List.ofFn (w.2 ((Oracle.RandomBits.number (q+1)).symm i)))

theorem fetch_value (t : Bits (width (Wide.count m q h) q h b l c r))
    (i : Wide.Slot q) (j : Fin h) (x : Wide.Index m q h) :
    fetch (Wide.count m q h) q h b l c r (List.ofFn t) i.val j.val x.val =
      fields (split m q h b l c r t).1 (split m q h b l c r t).2 i j x := by
  simp only [fetch, width, drawWidth, rowWidth, extraWidth, split_left, split_right, vector_part]
  unfold fields
  refine Prod.ext (Prod.ext rfl ?_) rfl
  let n := Wide.count m q h
  let u := (cut r (drawWidth n q h b l c + (q+1)*b) t).2
  let d := (cut (drawWidth n q h b l c) ((q+1)*b) u).1
  let a := (cut (n*l) ((q+1)*rowWidth n h b l c) d).1
  exact congrArg (fun y => List.ofFn (vector n l a y)) ((Wide.code m q h).apply_symm_apply x).symm

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem fetch_join (S : Setup P bits) (z : ℕ) (a : Bits r)
    (w : Record.Original.Trial S z m q h) (i : Wide.Slot q) (j : Fin h)
    (x : Wide.Index m q h) :
    fetch (Wide.count m q h) q h (bits z) (S.pairs z).length (S.coins z).length r
      (join S z a w) i.val j.val x.val = fields a w i j x := by
  unfold join
  rw [fetch_value, Equiv.apply_symm_apply]

theorem fetch_time {m q h r : ℕ → ℕ} (p : Inputs S W m q r)
    (hh : ComputableInPolyTime h encUnary encUnary)
    {X : Type} {e : X ↪ Word} {z i j x : X → ℕ} {ω : X → Word}
    (hz : ComputableInPolyTime z e encUnary) (hw : ComputableInPolyTime ω e encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun v => fetch (Wide.count (m (z v)) (q (z v)) (h (z v))) (q (z v))
      (h (z v)) (bits (z v)) (S.pairs (z v)).length (S.coins (z v)).length
      (r (z v)) (ω v) (i v) (j v) (x v)) e code := by
  have n := (count_time p hh).comp hz
  have l := p.size.pairs.comp hz
  have c := p.size.coins.comp hz
  have b := p.size.secret.comp hz
  have t := p.size.privateBits.comp hz
  have a := unary_mul' n l
  have k := unary_mul' n b
  have extra := unary_add' k (unary_mul' n c)
  have both := unary_add' l l
  have row := unary_add' both (unary_mul' (hh.comp hz) extra)
  have draw := unary_add' a (unary_mul' (unary_add' (p.size.queries.comp hz) (.const 1)) row)
  have u := Machine.skip_time hw t
  have v := take_time u draw
  have slot := part_time row hi (Machine.skip_time v a)
  have pair := take_time slot both
  have item := part_time extra hj (Machine.skip_time slot both)
  exact ((take_time hw t).prod (part_time l hx (take_time v a))).prod
    (((take_time pair l).prod (Machine.skip_time pair l)).prod
      (((part_time b hx (take_time item k)).prod (part_time c hx (Machine.skip_time item k))).prod
        (part_time b hi (Machine.skip_time u draw))))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape
