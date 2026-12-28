import Scratch.BeeKEMPPT.Research.matrix.KeyPacking

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (part part_time vector)

def old (C : Local) (z N l i : ℕ) (t : Word) : Word × Word :=
  C.pair (z, part l i (t.take (N*l)))

def fresh (C : Local) (z D N l j : ℕ) (t : Word) : Word × Word :=
  C.pair (z, part l j ((t.drop (N*l)).take (D*l)))

def address (C : Local) (z N l i : ℕ) (t : Word) : ℕ :=
  let pk := (old C z N l i t).1
  ((List.range N).find? (fun k ↦ decide ((old C z N l k t).1 = pk))).getD i

def draw (D N l c j a : ℕ) (t : Word) : Word :=
  part c (a + N*j) ((t.drop (N*l)).drop (D*l))

def text (C : Local) (z D N l j : ℕ) (x t : Word) : Word :=
  if j + 1 < D then (fresh C z D N l (j+1) t).2 else x

def cell (C : Local) (z D N l c j i : ℕ) (x t : Word) : Word :=
  let key := C.share (z, (old C z N l i t).1, (fresh C z D N l j t).2)
  let coins := draw D N l c j (address C z N l i t) t
  C.encrypt (((z, text C z D N l j x t), key), coins)

variable {A : Type} {e : A ↪ Word} {C : Local}
  {z D N l c j i a : A → ℕ} {x t : A → Word}

theorem old_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ old C (z b) (N b) (l b) (i b) (t b))
      e (encProd encBits encBits) :=
  ht.pair.comp (hz.prod (part_time hl hi (take_time htape (unary_mul' hN hl))))

theorem fresh_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ fresh C (z b) (D b) (N b) (l b) (j b) (t b))
      e (encProd encBits encBits) :=
  ht.pair.comp (hz.prod (part_time hl hj
    (take_time (bitsDropWithInput htape (unary_mul' hN hl)) (unary_mul' hD hl))))

theorem address_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ address C (z b) (N b) (l b) (i b) (t b)) e encUnary := by
  have key := (old_time ht hz hN hl hi htape).fst'
  have b := ComputableInPolyTime.fst e encUnary
  have k := ComputableInPolyTime.snd e encUnary
  have other := (old_time ht (hz.comp b) (hN.comp b) (hl.comp b) k (htape.comp b)).fst'
  exact optionGetDWithInput (findWith (other.decide_eq' (key.comp b)) id' (unary_range' hN)) hi

theorem draw_time (hD : ComputableInPolyTime D e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hc : ComputableInPolyTime c e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ draw (D b) (N b) (l b) (c b) (j b) (a b) (t b)) e encBits :=
  part_time hc (unary_add' ha (unary_mul' hN hj))
    (bitsDropWithInput (bitsDropWithInput htape (unary_mul' hN hl)) (unary_mul' hD hl))

theorem text_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hx : ComputableInPolyTime x e encBits) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ text C (z b) (D b) (N b) (l b) (j b) (x b) (t b))
      e encBits := by
  have next := unary_add' hj (.const 1)
  exact (unary_lt' next hD).ite_decide (fresh_time ht hz hD hN hl next htape).snd' hx

theorem cell_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hx : ComputableInPolyTime x e encBits) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ cell C (z b) (D b) (N b) (l b) (c b) (j b) (i b) (x b) (t b))
      e encBits := by
  have pub := (old_time ht hz hN hl hi htape).fst'
  have sec := (fresh_time ht hz hD hN hl hj htape).snd'
  have key := ht.share.comp (hz.prod (pub.prod sec))
  have msg := text_time ht hz hD hN hl hj hx htape
  have coins := draw_time hD hN hl hc hj (address_time ht hz hN hl hi htape) htape
  exact ht.encrypt.comp (((hz.prod msg).prod key).prod coins)

theorem vector_part {n b : ℕ} (t : Bits (n*b)) (i : Fin n) :
    part b i.val (List.ofFn t) = List.ofFn (vector n b t i) := by
  have h := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    omega
  intro j hj hj'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  change t _ = t (finProdFinEquiv (i, ⟨j,_⟩))
  apply congrArg t
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine
