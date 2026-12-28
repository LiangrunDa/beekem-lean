module

public import Proofs.BeeKEM.PPT.Scalar.KeyLaw
public import Proofs.BeeKEM.PPT.Scalar.CipherLaw
public import Proofs.BeeKEM.PPT.Frontier.MaskBits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import Mathlib.Data.List.OfFn
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (index index_fin part blocks cut vector headWidth width)

variable {n b a l : ℕ}

def fixed (b : ℕ) (x : Word) := List.ofFn (readBits b x)

theorem fixed_time {A : Type} {e : A ↪ Word} {b : A → ℕ} {x : A → Word}
    (hb : ComputableInPolyTime b e encUnary) (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun z ↦ fixed (b z) (x z)) e encBits := by
  have read := readBit_time.comp
    ((hx.comp (ComputableInPolyTime.fst e encUnary)).prod (ComputableInPolyTime.snd e encUnary))
  refine (bitTab_time (f := fun z ↦ readBit (x z)) hb read).of_enc_eq fun z ↦ ?_
  exact congrArg encBits (bitTab_value (f := readBit (x z))
    (v := readBits (b z) (x z)) (fun _ ↦ rfl)).symm

theorem split_left (x : Bits (a+b)) :
    (List.ofFn x).take a = List.ofFn ((cut a b x).1) := by
  rw [List.ofFn_add]
  simp
  rfl

theorem split_right (x : Bits (a+b)) :
    (List.ofFn x).drop a = List.ofFn ((cut a b x).2) := by
  rw [List.ofFn_add]
  simp
  rfl

theorem pack_cut (x : Bits a) (y : Bits b) :
    List.ofFn ((cut a b).symm (x,y)) = List.ofFn x ++ List.ofFn y := by
  let t := (cut a b).symm (x,y)
  have eq := List.take_append_drop a (List.ofFn t)
  rw [split_left, split_right] at eq
  simpa only [t, Equiv.apply_symm_apply] using eq.symm

theorem pack_vector (x : Tail n b) :
    List.ofFn ((vector n b).symm x) = (List.ofFn fun i ↦ List.ofFn (x i)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := congrFun (congrFun ((vector n b).apply_symm_apply x) i) j
  refine Eq.trans ?_ h
  change (vector n b).symm x _ = (vector n b).symm x (finProdFinEquiv (i,j))
  apply congrArg ((vector n b).symm x)
  ext
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

theorem pack_blocks (v : Block n b) :
    List.ofFn ((blocks n b).symm v) =
      (List.ofFn v.1.1 ++ (List.ofFn fun i ↦ List.ofFn (v.1.2 i)).flatten) ++
        (List.ofFn fun i ↦ List.ofFn (v.2 i)).flatten := by
  change List.ofFn ((cut (headWidth n b) (n*b)).symm
    ((cut b (n*b)).symm (v.1.1, (vector n b).symm v.1.2), (vector n b).symm v.2)) = _
  rw [pack_cut, pack_cut, pack_vector, pack_vector]

theorem part_tail (x : Bits (width n b)) (i : Fin n) :
    part b (n+1+i.val) (List.ofFn x) = List.ofFn ((blocks n b x).2 i) := by
  have h := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    rw [Product.width, Product.headWidth_eq, Nat.add_mul (n+1) i.val b]
    omega
  intro j hj hj'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  change x _ = x (Fin.natAdd (headWidth n b) (finProdFinEquiv (i, ⟨j,_⟩)))
  apply congrArg x
  apply Fin.ext
  simp only [Fin.val_natAdd, finProdFinEquiv_apply_val, Product.headWidth_eq, Nat.add_mul]
  rw [Nat.mul_comm b i.val]
  omega

theorem xor_word (x y : Bits b) :
    (List.ofFn x).zipWith Bool.xor (List.ofFn y) = List.ofFn (add x y) := by
  apply List.ext_getElem
  · simp
  intro i hi hi'
  simp [List.getElem_zipWith, add]

def joinWords (n : ℕ) (f : ℕ → Word) : Word := ((List.range n).map f).flatten

theorem joinWords_time {A : Type} {e : A ↪ Word} {n : A → ℕ} {f : A → ℕ → Word}
    (hn : ComputableInPolyTime n e encUnary)
    (hf : ComputableInPolyTime (fun p : A × ℕ ↦ f p.1 p.2) (encProd e encUnary) encBits) :
    ComputableInPolyTime (fun a ↦ joinWords (n a) (f a)) e encBits :=
  bitsFlatten (mapWith hf id' (unary_range' hn))

theorem joinWords_value {f : ℕ → Word} {v : Fin n → Word}
    (ok : ∀ i : Fin n, f i.val = v i) :
    joinWords n f = (List.ofFn v).flatten := by
  apply congrArg List.flatten
  exact (encList encBits).injective (tab_eq ok)

theorem idx_eq (i j : Addresses n) : index i = index j ↔ i = j := by
  cases i <;> cases j <;> simp [index, Fin.ext_iff]

def leftIndex (n k : ℕ) := if k ≤ n then k else k - n
def rightIndex (n k : ℕ) := if k ≤ n then k else 0

theorem left_value (k : Slot n) : leftIndex n k.val = index (edge k).1 := by
  unfold leftIndex edge
  split_ifs <;> simp only [index] <;> omega

theorem right_value (k : Slot n) : rightIndex n k.val = index (edge k).2 := by
  unfold rightIndex edge
  split_ifs <;> simp only [index] <;> omega

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (index index_fin part blocks headWidth part_head part_tape tapes)

variable {n l b : ℕ}

def headWord (b k : ℕ) (u : Word) (t : ℕ → ℕ → Word) (i : ℕ) :=
  if i < k then part b i u else t i i

def tailWord (n b k : ℕ) (u : Word) (t : ℕ → ℕ → Word) (j : ℕ) :=
  (t 0 (j+1)).zipWith Bool.xor (if n+1+j < k then part b (n+1+j) u else t (j+1) 0)

def packWords (n b k : ℕ) (u : Word) (t : ℕ → ℕ → Word) : Word :=
  (headWord b k u t 0 ++ joinWords n (fun j ↦ headWord b k u t (j+1))) ++
    joinWords n (tailWord n b k u t)

theorem packWords_value (k : ℕ) (u : Bits (Product.width n b)) (t : ℕ → ℕ → Word)
    (v : Table n b) (ok : ∀ i j, t (index i) (index j) = List.ofFn (v i j)) :
    packWords n b k (List.ofFn u) t =
      List.ofFn ((blocks n b).symm (prior k (blocks n b u) v)) := by
  rw [pack_blocks]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ (joinWords_value ?_)) (joinWords_value ?_)
  · change headWord b k (List.ofFn u) t (index (none : Addresses n)) = _
    rw [headWord, part_head, ok]
    simp only [index, prior, getHead]
    rw [apply_ite List.ofFn]
    rfl
  · intro j
    change headWord b k (List.ofFn u) t (index (some j)) = _
    rw [headWord, part_head, ok]
    simp only [index, prior, getHead]
    rw [apply_ite List.ofFn]
    rfl
  · intro j
    have h₁ := ok none (some j)
    have h₂ := ok (some j) none
    simp only [index] at h₁ h₂
    rw [tailWord, h₁, h₂, part_tail]
    simp only [prior]
    split <;> exact xor_word _ _

def localRow (C : Local) (z l : ℕ) (r : Word) (i : ℕ) := C.pair (z, part l i r)

def exposed (C : Local) (z l : ℕ) (r x : Word) (s i : ℕ) : Word :=
  if i = s then x else (localRow C z l r i).1

theorem exposed_value (C : Local) (z : ℕ) (r : Bits (headWidth n l)) (x : Word)
    (s i : Addresses n) :
    exposed C z l (List.ofFn r) x (index s) (index i) =
      Function.update (fun j ↦ (C.pair (z, List.ofFn (tapes n l r j))).1) s x i := by
  by_cases h : i = s
  · simp [exposed, h]
  · simp only [exposed, idx_eq, ite_eq_right h, localRow, part_tape, Function.update_of_ne h]

theorem exposed_array (C : Local) (z : ℕ) (r : Bits (headWidth n l)) (x : Word)
    (s : Addresses n) :
    tab (n+1) (exposed C z l (List.ofFn r) x (index s)) =
      array (Function.update (fun j ↦ (C.pair (z, List.ofFn (tapes n l r j))).1) s x) := by
  unfold array
  refine tab_eq fun i ↦ ?_
  simpa only [index_fin] using exposed_value C z r x s (finSuccEquiv n i)

def cellWord (C : Local) (z l b : ℕ) (w f a : Word) (r c i j : ℕ) : Word :=
  let q := unpair w
  let x := unpair q.1
  fixed b (if i = r then
      if j = c then q.2
      else C.share (z, exposed C z l a x.2 r i, (localRow C z l f j).2)
    else C.share (z, exposed C z l f x.1 c j, (localRow C z l a i).2))

def slotWords (C : Local) (z n l b k : ℕ) (w f a u : Word) : Word :=
  let x := unpair (unpair w).1
  let r := leftIndex n k
  let c := rightIndex n k
  let f' := tab (n+1) (exposed C z l f x.1 c)
  let a' := tab (n+1) (exposed C z l a x.2 r)
  frame (frame (f',a'), packWords n b k u (cellWord C z l b w f a r c))

theorem slotWords_value (C : Local) (z : ℕ) (w : Word) (k : Slot n) (p : LocalTapes n l b) :
    slotWords C z n l b k.val w (List.ofFn p.1.1) (List.ofFn p.1.2) (List.ofFn p.2) =
      wordSlot C z n l b w k p := by
  simp only [slotWords, left_value, right_value, exposed_array, wordSlot]
  apply congrArg (fun v ↦ frame (_, v))
  refine packWords_value _ _ _ _ fun i j ↦ ?_
  simp only [cellWord, idx_eq, exposed_value, localRow, part_tape]
  split_ifs <;> rfl

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

end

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

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)

def unpackTape (d a : ℕ) (t : Word) : ℕ × Word × Word × Word :=
  let k := ofBits (t.take d)
  let rest := t.drop d
  let tables := rest.take (a+a)
  (k, tables.take a, tables.drop a, rest.drop (a+a))

theorem unpackTape_value (n l b : ℕ) (x : Bits (total n l b)) :
    unpackTape (Nat.clog 2 (2*n+1)) (localWidth n l) (List.ofFn x) =
      let p := unroll n l b x
      ((rank _ p.1).val, List.ofFn p.2.1.1, List.ofFn p.2.1.2, List.ofFn p.2.2) := by
  dsimp only [unpackTape]
  rw [split_left, split_right, split_left, split_right, split_left, split_right, rank_word]
  rfl

def convertWords (C : Local) (z n l b : ℕ) (w t : Word) :=
  let p := unpackTape (Nat.clog 2 (2*n+1)) (localWidth n l) (fixed (total n l b) t)
  if p.1 < 2*n+1 then slotWords C z n l b p.1 w p.2.1 p.2.2.1 p.2.2.2 else []

theorem convertWords_value (C : Local) (n l b : ℕ → ℕ) (x : (ℕ × Word) × Word) :
    convertWords C x.1.1 (n x.1.1) (l x.1.1) (b x.1.1) x.1.2 x.2 = encode C n l b x := by
  unfold convertWords fixed
  rw [unpackTape_value]
  dsimp only [encode]
  split
  · rename_i h
    let y := unroll (n x.1.1) (l x.1.1) (b x.1.1) (readBits _ x.2)
    exact slotWords_value C x.1.1 x.1.2 ⟨(rank _ y.1).val,h⟩ y.2
  · rfl

theorem unpackTape_time {A : Type} {e : A ↪ Word} {d a : A → ℕ} {t : A → Word}
    (hd : ComputableInPolyTime d e encUnary) (ha : ComputableInPolyTime a e encUnary)
    (ht : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun x ↦ unpackTape (d x) (a x) (t x)) e
      (encProd encNat (encProd encBits (encProd encBits encBits))) := by
  have number := bitsToNat.comp (take_time ht hd)
  have rest := bitsDropWithInput ht hd
  have tables := take_time rest (unary_add' ha ha)
  exact number.prod ((take_time tables ha).prod ((bitsDropWithInput tables ha).prod
    (bitsDropWithInput rest (unary_add' ha ha))))

theorem convertWords_time {A : Type} {e : A ↪ Word} {z n l b : A → ℕ}
    {w t : A → Word} {C : Local} (htime : LocalTime C)
    (hz : ComputableInPolyTime z e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hw : ComputableInPolyTime w e encBits) (ht : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun x ↦ convertWords C (z x) (n x) (l x) (b x) (w x) (t x))
      e encBits := by
  have count := unary_add' (unary_mul' (.const 2) hn) (.const 1)
  have d := (unary_clog_const 2).comp count
  have a := unary_add' hl (unary_mul' hn hl)
  have extra := unary_mul' hn hb
  have block := unary_add' (unary_add' hb extra) extra
  have size := unary_add' d (unary_add' (unary_add' a a) block)
  have p := unpackTape_time d a (fixed_time size ht)
  have flag := binary_lt' p.fst' (unary_to_binary.comp count)
  exact flag.ite_decide (slotWords_time htime hz hn hl hb p.fst' hw p.snd'.fst'
    p.snd'.snd'.fst' p.snd'.snd'.snd') (.const [])

theorem encode_time {C : Local} {n l b : ℕ → ℕ} (ht : LocalTime C)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (encode C n l b) (encProd (encProd encUnary encBits) encBits) encBits := by
  have x := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have t := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have go := convertWords_time ht x.fst' (hn.comp x.fst') (hl.comp x.fst') (hb.comp x.fst') x.snd' t
  exact go.of_enc_eq fun r ↦ congrArg encBits (convertWords_value C n l b r).symm

variable {P : ℕ → Suite} {bits copies : ℕ → ℕ} {S : Setup P bits} {W : PPT.Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] [∀ z, MeasurableSingletonClass (P z).DK]

theorem product_hkr {m q r : ℕ → ℕ} (H : ∀ z, Product.Payload (P z) (copies z) (bits z))
    (p : Inputs S W m q r) (hc : ComputableInPolyTime copies encUnary encUnary)
    (secure : HKR S W) :
    HKR (Product.setup S H) (Product.wire S H W) :=
  hkr H p hc secure (encode_time p.good.time hc p.size.pairs p.size.secret)

end Proofs.BeeKEM.Security.ScalarTransfer.KeyLaw

end
