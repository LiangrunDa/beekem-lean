module

public import CslibFrontier.Crypto.Game.Hybrid
public import Proofs.BeeKEM.PPT.Scalar.Keys
public import Proofs.BeeKEM.PPT.Scalar.CipherLaw
public import Proofs.BeeKEM.PPT.Scalar.Record

@[expose] public section

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open KeyLaw (pack_cut pack_vector pack_blocks joinWords joinWords_time joinWords_value)

variable {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {H : ∀ z, Payload (R z) (copies z) (bits z)} {W : Wire R}

structure Payload.Program (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) where
  length : ComputableInPolyTime (fun z => (H z).length) encUnary encUnary
  encode : ℕ × Word × Word → Word
  time : ComputableInPolyTime encode (encProd encUnary (encProd encBits encBits)) encBits
  correct : ∀ z x (t : Bits (H z).length),
    encode (z,message S z x,List.ofFn t) =
      List.ofFn ((vector (copies z) (bits z)).symm ((H z).write (row ((H z).seed t) x)))

namespace Machine

variable {n b : ℕ} {C : PPT.Local}

theorem array_read {α : Type} (e : α ↪ Word) (x : Addresses n → α) (i : Addresses n) :
    Fields.get (wordArray n e x) (index i) = e (x i) := by
  obtain ⟨j,rfl⟩ := (finSuccEquiv n).surjective i
  rw [index_fin]
  exact Fields.get_arr (fun k => e (x (finSuccEquiv n k))) j

theorem array_write {α : Type} (e : α ↪ Word) (x : Addresses n → α)
    {f : ℕ → Word} (ok : ∀ i, f (index i) = e (x i)) :
    Fields.tab (n+1) f = wordArray n e x := by
  refine Fields.tab_eq (v := fun k => e (x (finSuccEquiv n k))) fun k => ?_
  simpa only [index_fin] using ok (finSuccEquiv n k)

theorem zero_pad (h : Head n b) :
    List.ofFn ((blocks n b).symm (h,fun _ _ => false)) =
      List.ofFn h.1 ++ (List.ofFn fun i => List.ofFn (h.2 i)).flatten ++
        List.replicate (n*b) false := by
  rw [pack_blocks]
  refine congrArg (fun a => List.ofFn h.1 ++ (List.ofFn fun i => List.ofFn (h.2 i)).flatten ++ a)
    ?_
  rw [← pack_vector]
  exact List.ofFn_const (n*b) false

def generate (S : Setup R bits) (copies : ℕ → ℕ) (C : PPT.Local) (a : ℕ × Word) : Word × Word :=
  let n := copies a.1
  let f := fun i => C.pair (a.1, part (S.pairs a.1).length i a.2)
  (Fields.tab (n+1) (fun i => (f i).1),
    joinWords (n+1) (fun i => (f i).2) ++ List.replicate (n * bits a.1) false)

theorem generate_time (size : Sizes S m q r) (ht : LocalTime C)
    (hn : ComputableInPolyTime copies encUnary encUnary) :
    ComputableInPolyTime (generate S copies C) (encProd encUnary encBits)
      (encProd encBits encBits) := by
  let e := encProd encUnary encBits
  have z := ComputableInPolyTime.fst encUnary encBits
  have t := ComputableInPolyTime.snd encUnary encBits
  have x := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have one := ht.pair.comp ((z.comp x).prod
    (part_time (size.pairs.comp (z.comp x)) i (t.comp x)))
  have count := unary_add' (hn.comp z) (.const 1)
  have zero := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate (unary_mul' (hn.comp z) (size.secret.comp z)) (.const false))
  let f := fun a : ℕ × Word => fun j => C.pair (a.1,part (S.pairs a.1).length j a.2)
  exact (Fields.tab_time (f := fun a j => (f a j).1) count one.fst').prod
    (bitsAppend (joinWords_time (f := fun a j => (f a j).2) count one.snd') zero)

theorem generate_correct (H : ∀ z, Payload (R z) (copies z) (bits z))
    (ok : PairCorrect S W C) (z : ℕ) (t : Bits ((setup S H).pairs z).length) :
    let p := (((setup S H).pairs z).run t).value
    generate S copies C (z,List.ofFn t) = ((wire S H W).pk z p.1, message (setup S H) z p.2) := by
  let p := (((setup S H).pairs z).run t).value
  let f := fun i => C.pair (z,part (S.pairs z).length i (List.ofFn t))
  have read (i : Addresses (copies z)) :
      f (index i) = (W.pk z (p.1 i), message S z (p.2 i)) := by
    change C.pair (z,part (S.pairs z).length (index i) (List.ofFn
      (show Bits (headWidth (copies z) (S.pairs z).length) from t))) = _
    rw [part_tape]
    exact ok z _
  refine Prod.ext (array_write (W.pk z) p.1 (f := fun j => (f j).1)
    (fun i => congrArg Prod.fst (read i))) ?_
  change joinWords (copies z+1) (fun i => (f i).2) ++ List.replicate (copies z*bits z) false =
    List.ofFn ((blocks (copies z) (bits z)).symm
      (headEquiv (copies z) (bits z) (S.e z ∘ p.2), fun _ _ => false))
  rw [zero_pad, joinWords_value (v := fun j => message S z (p.2 (finSuccEquiv (copies z) j)))]
  · rw [List.ofFn_succ, List.flatten_cons]
    rfl
  intro i
  simpa only [index_fin] using congrArg Prod.snd (read (finSuccEquiv (copies z) i))

def agree (copies bits : ℕ → ℕ) (C : PPT.Local) (a : ℕ × Word × Word) : Word :=
  KeyLaw.packWords (copies a.1) (bits a.1) 0 [] (fun i j =>
    C.share (a.1,Fields.get a.2.1 i,part (bits a.1) j a.2.2))

theorem agree_time (ht : LocalTime C)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hb : ComputableInPolyTime bits encUnary encUnary) :
    ComputableInPolyTime (agree copies bits C)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  let e := encProd encUnary (encProd encBits encBits)
  have z := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have t := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have first := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have x := first.fst'
  have i := first.snd'
  have j := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have pub := Fields.get_time (t.fst'.comp x) i
  have msg := part_time (hb.comp (z.comp x)) j (t.snd'.comp x)
  let f := fun (a : ℕ × Word × Word) i j =>
    C.share (a.1,Fields.get a.2.1 i,part (bits a.1) j a.2.2)
  exact KeyLaw.packWords_time (t := f) (hn.comp z) (hb.comp z) (.const 0) (.const [])
    (ht.share.comp ((z.comp x).prod (pub.prod msg)))

theorem agree_correct (H : ∀ z, Payload (R z) (copies z) (bits z)) (ok : ShareCorrect S W C)
    (z : ℕ) (a : Public (R z) (copies z)) (s : Private (R z) (copies z)) :
    agree copies bits C (z,(wire S H W).pk z a,message (setup S H) z s) =
      List.ofFn ((setup S H).enc z ((family S H z).share a s)) := by
  let f := fun i j => C.share (z,Fields.get (wordArray (copies z) (W.pk z) a) i,
    part (bits z) j (message (setup S H) z s))
  have e (i j : Addresses (copies z)) :
      f (index i) (index j) = List.ofFn (table (S.key z) a s i j) := by
    unfold f
    rw [array_read, part_message]
    exact ok z _ _
  have h := KeyLaw.packWords_value 0 (fun _ => false) f _ e
  have eq : KeyLaw.packWords (copies z) (bits z) 0 [] f =
      KeyLaw.packWords (copies z) (bits z) 0
        (List.ofFn (fun _ : Fin (width (copies z) (bits z)) => false)) f := by
    unfold KeyLaw.packWords KeyLaw.headWord KeyLaw.tailWord
    simp
  refine eq.trans (h.trans ?_)
  simp only [prior, Nat.not_lt_zero, ite_false]
  rfl

end Machine
end Proofs.BeeKEM.Security.ScalarTransfer.Product

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open KeyLaw (split_left split_right xor_word)

variable {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {H : ∀ z, Payload (R z) (copies z) (bits z)} {W : Wire R}
    {C : PPT.Local}

namespace Machine

variable {n b : ℕ}

def headers (C : PPT.Local) (z n b c : ℕ) (msg key coins : Word) : Word :=
  Fields.tab (n+1) (fun i => C.encrypt (((z,part b i msg),part b i key),
    part c i (coins.take (headWidth n c))))

def sealAll (S : Setup R bits) (copies : ℕ → ℕ) (C : PPT.Local)
    (payload : ℕ × Word × Word → Word) : Seal := fun a =>
  let z := a.1.1.1
  let n := copies z
  let b := bits z
  let c := (S.coins z).length
  let msg := a.1.1.2
  let key := a.1.2
  let coins := a.2
  let record := payload (z,part b 0 msg, coins.drop (headWidth n c))
  frame (headers C z n b c msg key coins, (key.drop (headWidth n b)).zipWith Bool.xor record)

theorem skip_time {A : Type} {e : A ↪ Word} {w : A → Word} {j : A → ℕ}
    (hw : ComputableInPolyTime w e encBits) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => (w a).drop (j a)) e encBits :=
  (bits_encList_polyTime encBool).2.comp ((dropUnary (encA := encBool) (encL := encList encBool)).comp
    (((bits_encList_polyTime encBool).1.comp hw).prod hj))

theorem sealAll_time (prog : Payload.Program S H) (size : Sizes S m q r)
    (ht : LocalTime C) (hn : ComputableInPolyTime copies encUnary encUnary) :
    SealTime (sealAll S copies C prog.encode) := by
  let word := encProd encUnary encBits
  let pre := encProd word encBits
  let e := encProd pre encBits
  have a := ComputableInPolyTime.fst pre encBits
  have z := a.fst'.fst'
  have msg := a.fst'.snd'
  have key := a.snd'
  have coins := ComputableInPolyTime.snd pre encBits
  have n := hn.comp z
  have b := size.secret.comp z
  have c := size.coins.comp z
  have lc := unary_add' c (unary_mul' n c)
  have lb := unary_add' b (unary_mul' n b)
  have record := prog.time.comp (z.prod ((part_time b (.const 0) msg).prod (skip_time coins lc)))
  have tail := bitsZipWithInput Bool.xor (skip_time key lb) record
  have x := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have text := part_time (b.comp x) i (msg.comp x)
  have secret := part_time (b.comp x) i (key.comp x)
  have random := part_time (c.comp x) i ((take_time coins lc).comp x)
  have ct := ht.encrypt.comp ((((z.comp x).prod text).prod secret).prod random)
  let f := fun (y : ((ℕ × Word) × Word) × Word) j => C.encrypt (((y.1.1.1,
    part (bits y.1.1.1) j y.1.1.2),part (bits y.1.1.1) j y.1.2),
    part (S.coins y.1.1.1).length j (y.2.take (headWidth (copies y.1.1.1) (S.coins y.1.1.1).length)))
  exact frame_time.comp ((Fields.tab_time (f := f) (unary_add' n (.const 1)) ct).prod tail)

theorem headers_correct (H : ∀ z, Payload (R z) (copies z) (bits z)) (ok : EncryptCorrect S W C)
    (z : ℕ) (x : Private (R z) (copies z)) (k : Bits (width (copies z) (bits z)))
    (t : Bits (tapeWidth (H z) (S.coins z).length)) :
    headers C z (copies z) (bits z) (S.coins z).length
      (message (setup S H) z x) (List.ofFn k) (List.ofFn t) =
    wordArray (copies z) (W.ct z)
      (((family S H z).enc (blocks (copies z) (bits z) k) x t).1) := by
  unfold headers
  apply array_write
  intro i
  rw [part_message, part_head, split_left, part_tape]
  exact ok z _ _ _

theorem tail_correct (x y : Tail n b) :
    (List.ofFn ((vector n b).symm x)).zipWith Bool.xor (List.ofFn ((vector n b).symm y)) =
    tailWord n b (shift x y) := by
  rw [xor_word]
  rfl

theorem sealAll_correct (prog : Payload.Program S H) (ok : EncryptCorrect S W C)
    (z : ℕ) (x : Private (R z) (copies z)) (k : Bits (width (copies z) (bits z)))
    (t : Bits (tapeWidth (H z) (S.coins z).length)) :
    sealAll S copies C prog.encode (((z,message (setup S H) z x),List.ofFn k),List.ofFn t) =
      (wire S H W).ct z ((family S H z).enc (blocks (copies z) (bits z) k) x t) := by
  let y := (family S H z).enc (blocks (copies z) (bits z) k) x t
  change _ = frame (wordArray (copies z) (W.ct z) y.1,tailWord (copies z) (bits z) y.2)
  unfold sealAll
  apply congrArg frame
  refine Prod.ext (headers_correct H ok z x k t) ?_
  dsimp only
  rw [show 0 = index (none : Addresses (copies z)) from rfl, part_message,
    split_right, split_right, prog.correct]
  let r := (H z).write (row ((H z).seed (coinTapes (H z) (S.coins z).length t).2) (x none))
  have eq : (cut (headWidth (copies z) (bits z)) (copies z * bits z) k).2 =
      (vector (copies z) (bits z)).symm (blocks (copies z) (bits z) k).2 :=
    ((vector (copies z) (bits z)).symm_apply_apply _).symm
  rw [eq]
  exact tail_correct (blocks (copies z) (bits z) k).2 r

end Machine
end Proofs.BeeKEM.Security.ScalarTransfer.Product

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open Turing.MultiTapeTM
open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {n b c : ℕ}

theorem index_inj : Function.Injective (index (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [index]
  exact Fin.ext

def splice (i : Addresses n) (w : Bits b × Bits c) (v : Bundle n b c) : Bundle n b c :=
  (Function.update v.1 i w.1, Function.update v.2.1 i w.2, v.2.2)

def step (i : ℕ) (dir : Bool) := if dir then i+1 else i

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z))

def mixed (z : ℕ) (p : MessagePair Word) (l : ℕ) : Private (R z) (copies z) :=
  fun j => if l ≤ index j then unpack (setup S H) z p.msg₀ j else unpack (setup S H) z p.msg₁ j

variable {S} {W : Wire R} {C : PPT.Local} {z : ℕ}

theorem part_correct (ok : EncryptCorrect S W C) {w : Word}
    (hw : PPT.valid (setup S H) z w = true) (j : Addresses (copies z))
    (k : Bits (bits z)) (t : Bits (S.coins z).length) :
    C.encrypt (((z,part (bits z) (index j) w),List.ofFn k),List.ofFn t) =
      W.ct z ((R z).enc ((S.key z).symm k) (unpack (setup S H) z w j)
        ((S.coins z).run t).value) := by
  have he := part_message S H z (unpack (setup S H) z w) j
  rw [show message (setup S H) z (unpack (setup S H) z w) = w from beq_iff_eq.mp hw] at he
  rw [he]
  exact ok z _ _ _

theorem cell_correct (ok : EncryptCorrect S W C) (p : MessagePair Word)
    (h₀ : PPT.valid (setup S H) z p.msg₀ = true) (h₁ : PPT.valid (setup S H) z p.msg₁ = true)
    (i : Addresses (copies z)) (dir : Bool)
    (w : Bits (bits z) × Bits (S.coins z).length) (v : RowTape (copies := copies) S z)
    (j : Addresses (copies z)) :
    cell C z (bits z) (S.coins z).length (index i) p
      (C.encrypt (((z,part (bits z) (index i) (p.select dir)),List.ofFn w.1), List.ofFn w.2))
      (List.ofFn ((tapes (copies z) (bits z)).symm v.1))
      (List.ofFn ((tapes (copies z) (S.coins z).length).symm v.2.1)) (index j) =
    W.ct z ((envelope (S.key z) (fun u => ((S.coins z).run u).value)
      (mixed S H z p (step (index i) dir)) (splice i w v)).1 j) := by
  by_cases h : j = i
  · subst j
    cases dir
    · simp only [cell, ite_true, envelope, mixed, step, Bool.false_eq_true, ite_false, le_refl,
        splice, Function.update_self]
      exact part_correct H ok h₀ i _ _
    · simp only [cell, ite_true, envelope, mixed, step, Nat.not_succ_le_self, ite_false,
        splice, Function.update_self]
      exact part_correct H ok h₁ i _ _
  have hi := index_inj.ne h
  simp only [cell, ite_eq_right hi, part_tape, Equiv.apply_symm_apply, envelope, mixed, splice,
    Function.update_of_ne h]
  by_cases hle : index i ≤ index j
  · have e : step (index i) dir ≤ index j := by unfold step; split <;> omega
    rw [ite_eq_left e, ite_eq_left hle]
    exact part_correct H ok h₀ j _ _
  have e : ¬ step (index i) dir ≤ index j := by unfold step; split <;> omega
  rw [ite_eq_right e, ite_eq_right hle]
  exact part_correct H ok h₁ j _ _

theorem response_correct (ok : EncryptCorrect S W C) (p : MessagePair Word)
    (h₀ : PPT.valid (setup S H) z p.msg₀ = true) (h₁ : PPT.valid (setup S H) z p.msg₁ = true)
    (i : Addresses (copies z)) (dir : Bool)
    (w : Bits (bits z) × Bits (S.coins z).length) (v : RowTape (copies := copies) S z) :
    response C z (copies z) (bits z) (S.coins z).length (index i) p
      (C.encrypt (((z,part (bits z) (index i) (p.select dir)),List.ofFn w.1), List.ofFn w.2))
      (List.ofFn ((tapes (copies z) (bits z)).symm v.1))
      (List.ofFn ((tapes (copies z) (S.coins z).length).symm v.2.1))
      (List.ofFn ((vector (copies z) (bits z)).symm v.2.2)) =
    encWord S H W z (mixed S H z p (step (index i) dir)) (splice i w v) := by
  let y := envelope (S.key z) (fun u => ((S.coins z).run u).value)
    (mixed S H z p (step (index i) dir)) (splice i w v)
  unfold response
  change _ = frame (encList encBits (List.ofFn fun j => W.ct z (y.1 (finSuccEquiv (copies z) j))),
    List.ofFn ((vector (copies z) (bits z)).symm v.2.2))
  apply congrArg frame
  refine Prod.ext ?_ rfl
  apply congrArg (encList encBits)
  refine List.ext_getElem (by simp) ?_
  intro j h₁' h₂'
  have hj : j < copies z + 1 := by simpa using h₂'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  simpa only [index_fin] using cell_correct H ok p h₀ h₁ i dir w v (finSuccEquiv _ ⟨j,hj⟩)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

end

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_bind_bijective
  uniformOfFintype_bind_bind_fst_equiv uniformOfFintype_prod)

variable {n b c : ℕ} {α β : Type}

def exchange (i : Addresses n) :
    (Bits b × Bits c) × Bundle n b c ≃ Bundle n b c × (Bits b × Bits c) where
  toFun x := (splice i x.1 x.2, x.2.1 i, x.2.2.1 i)
  invFun y := ((y.1.1 i, y.1.2.1 i), splice i y.2 y.1)
  left_inv x := by simp [splice]
  right_inv y := by simp [splice]

theorem reinsert (i : Addresses n) (g : Bundle n b c → PMF β) :
    ((uniformOfFintype (Bits b)).bind fun w =>
      (uniformOfFintype (Bits c)).bind fun t =>
      (uniformOfFintype (Addresses n → Bits b)).bind fun h =>
      (uniformOfFintype (Addresses n → Bits c)).bind fun r =>
      (uniformOfFintype (Tail n b)).bind fun u =>
        g (splice i (w,t) (h,r,u))) =
    (uniformOfFintype (Bundle n b c)).bind g := by
  have e := uniformOfFintype_bind_bind_fst_equiv (exchange i) g
  simpa only [Bundle, ← uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map,
    Function.comp_def] using! e

theorem sample [Fintype α] [Nonempty α] (e : Bits n ≃ α) (f : Word → PMF β) :
    (BitString.sampleList n).eval.bind f =
    (uniformOfFintype α).bind (fun x => f (List.ofFn (e.symm x))) := by
  rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
  exact uniformOfFintype_bind_bijective e.bijective (by intro t; simp)

variable {σ : Type} {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) (W : Wire R)

def hybrid (z : ℕ) (A : Stage σ) (p : ThinCPA.Out σ) (l : ℕ) : PMF Bool :=
  (uniformOfFintype (RowTape (copies := copies) S z)).bind fun v =>
    (A.guess p.2 (encWord S H W z (mixed S H z p.1 l) v)).eval

variable {S W} {z : ℕ} {C : PPT.Local}

theorem adjacent (ok : EncryptCorrect S W C) (A : ℕ → Stage σ) (p : ThinCPA.Out σ)
    (h₀ : PPT.valid (setup S H) z p.1.msg₀ = true) (h₁ : PPT.valid (setup S H) z p.1.msg₁ = true)
    (i : Addresses (copies z)) (dir : Bool) :
    (drawCipher S C z (part (bits z) (index i) (p.1.select dir)) >>=
      finish S copies C A z (index i,p)).eval =
    hybrid S H W z (A z) p (step (index i) dir) := by
  simp only [drawCipher, finish, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  apply Eq.trans _ (reinsert i (fun v =>
    ((A z).guess p.2 (encWord S H W z (mixed S H z p.1 (step (index i) dir)) v)).eval))
  rw [sample (Equiv.refl (Bits (bits z)))]
  congr 1
  funext k
  rw [sample (Equiv.refl (Bits (S.coins z).length))]
  congr 1
  funext t
  rw [sample (tapes (copies z) (bits z))]
  congr 1
  funext h
  rw [sample (tapes (copies z) (S.coins z).length)]
  congr 1
  funext r
  rw [sample (vector (copies z) (bits z))]
  congr 1
  funext u
  exact congrArg (fun ct => ((A z).guess p.2 ct).eval)
    (response_correct H ok p.1 h₀ h₁ i dir (k,t) (h,r,u))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

end

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib.Probability.PMF (uniformOfFintype)
open Turing.MultiTapeTM

variable {σ : Type} {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) (W : Wire R)

def trial (z : ℕ) (A : Stage σ) (l : ℕ) : PMF Bool :=
  (A.choose []).eval.bind fun p =>
    if PPT.valid (setup S H) z p.1.msg₀ && PPT.valid (setup S H) z p.1.msg₁
    then hybrid S H W z A p l
    else PMF.pure false

def average (n : ℕ) (f : ℕ → PMF Bool) (dir : Bool) : PMF Bool :=
  (uniformOfFintype (Fin (dyadicSize n))).bind fun i =>
    if i.val < n + 1 then f (step i.val dir) else PMF.pure false

theorem average_law {S : Setup R bits} {W : Wire R} {C : PPT.Local}
    (ok : EncryptCorrect S W C) (z : ℕ) (A : ℕ → Stage σ) (dir : Bool) :
    compared S H z (drawCipher S C z) (A z) (finish S copies C A z) dir =
      average (copies z) (trial S H W z (A z)) dir := by
  unfold compared average
  rw [PMF.bind_comm]
  congr 1
  funext i
  by_cases hi : i.val < copies z + 1
  · rw [ite_eq_left hi]
    unfold trial
    congr 1
    funext p
    simp only [decide_eq_true hi, Bool.true_and]
    split
    · rename_i both
      obtain ⟨h₀,h₁⟩ := Bool.and_eq_true _ _ |>.mp both
      simpa only [index_fin] using
        adjacent H ok A p h₀ h₁ (finSuccEquiv _ ⟨i.val,hi⟩) dir
    · rfl
  simp [hi]

section Endpoints

variable [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]

theorem start (z : ℕ) (A : Stage σ) :
    trial S H W z A 0 =
      play (PPT.valid (setup S H) z) (PPT.encrypt (setup S H) (wire S H W).ciphertext z) A false := by
  unfold trial play
  congr 1
  funext p
  split
  · rw [encrypt_law, PMF.bind_map]
    have e : mixed S H z p.1 0 = unpack (setup S H) z p.1.msg₀ := by
      funext j
      exact ite_eq_left (Nat.zero_le _)
    unfold hybrid
    rw [e]
    rfl
  · rfl

theorem stop (z : ℕ) (A : Stage σ) :
    trial S H W z A (copies z+1) =
      play (PPT.valid (setup S H) z) (PPT.encrypt (setup S H) (wire S H W).ciphertext z) A true := by
  unfold trial play
  congr 1
  funext p
  split
  · rw [encrypt_law, PMF.bind_map]
    have e : mixed S H z p.1 (copies z+1) = unpack (setup S H) z p.1.msg₁ := by
      funext j
      exact ite_eq_right (Nat.not_le_of_lt (index_lt j))
    unfold hybrid
    rw [e]
    rfl
  · rfl

end Endpoints

open Finset
open scoped NNReal

theorem padded (n : ℕ) (f : ℕ → ℝ) (g : ℝ) :
    (∑ i : Fin (dyadicSize n), ((if i.val < n+1 then f (i.val+1) else g) -
      (if i.val < n+1 then f i.val else g))) = f (n+1) - f 0 := by
  let u (j : ℕ) := (if j < n+1 then f (j+1) else g) - (if j < n+1 then f j else g)
  calc
    _ = ∑ j ∈ range (dyadicSize n), u j := Fin.sum_univ_eq_sum_range u _
    _ = ∑ j ∈ range (n+1), u j := by
      symm
      refine sum_subset (range_mono (lt_dyadicSize n)) fun j _ hj => ?_
      simp only [u, ite_eq_right (show ¬ j < n+1 from mt mem_range.mpr hj), sub_self]
    _ = ∑ j ∈ range (n+1), (f (j+1) - f j) := by
      refine sum_congr rfl fun j hj => ?_
      simp only [u, ite_eq_left (mem_range.mp hj)]
    _ = _ := sum_range_sub f (n+1)

theorem pite (P : Prop) [Decidable P] (a b : PMF Bool) :
    ((if P then a else b) true).toReal = if P then (a true).toReal else (b true).toReal := by
  split <;> rfl

theorem gap (n : ℕ) (f : ℕ → PMF Bool) :
    Cslib.Crypto.Game.advantage (average n f true) (average n f false) =
      Cslib.Crypto.Game.advantage (f (n+1)) (f 0) / dyadicSize n := by
  apply NNReal.eq
  rw [Cslib.Crypto.Game.coe_advantage, NNReal.coe_div, Cslib.Crypto.Game.coe_advantage]
  simp only [average, Cslib.Crypto.Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum,
    NNReal.coe_natCast, Cslib.Crypto.Game.coe_succProbability, Fintype.card_fin, ← sub_div,
    ← sum_sub_distrib, step, Bool.false_eq_true, ite_true, ite_false, pite]
  rw [padded n (fun j => (f j true).toReal), abs_div, abs_of_nonneg (show (0 : ℝ) ≤ dyadicSize n from Nat.cast_nonneg _)]

variable {S W} {m q r : ℕ → ℕ}
  [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]
  [∀ z, MeasurableSpace (R z).DK] [∀ z, MeasurableSpace (R z).Coins]
  [∀ z, Countable (R z).Coins] [∀ z, MeasurableSingletonClass (R z).DK]
  [∀ z, MeasurableSingletonClass (R z).Coins]

theorem singleCPA (p : Inputs S W m q r) (se : SingleCPA S W)
    (hn : ComputableInPolyTime copies encUnary encUnary) :
    SingleCPA (setup S H) (wire S H W) := by
  intro σ state A hA
  have small := single S H p se hn hA (finish_time p hn hA)
  have scaled := small.polynomiallyBounded_mul
    (dyadicSize_polynomiallyBounded.comp hn.polynomiallyBounded)
  convert scaled using 1
  funext z
  have pos : (0 : ℝ≥0) < dyadicSize (copies z) := by exact_mod_cast dyadicSize_pos _
  dsimp only [Function.comp_apply]
  rw [average_law H p.good.encrypt, average_law H p.good.encrypt, gap,
    mul_div_cancel₀ _ pos.ne', start, stop]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Machine

variable {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {H : ∀ z, Payload (R z) (copies z) (bits z)} {W : Wire R}
    (p : Inputs S W m q r) (prog : Payload.Program S H)
    (hn : ComputableInPolyTime copies encUnary encUnary)

def program : PPT.Local where
  pair := generate S copies p.program
  share := agree copies bits p.program
  encrypt := sealAll S copies p.program prog.encode

include hn in
theorem algorithms : Algorithms (setup S H) (wire S H W) (program p prog) where
  time := ⟨generate_time p.size p.good.time hn, agree_time p.good.time hn p.size.secret,
    sealAll_time prog p.size p.good.time hn⟩
  keys := generate_correct H p.good.keys
  share := agree_correct H p.good.share
  encrypt := sealAll_correct prog p.good.encrypt

def inputs : Inputs (setup S H) (wire S H W) m q r where
  size := sizes S H p.size hn prog.length
  program := program p prog
  good := algorithms p prog hn
  coin := codec S H

def boxes : Boxes (inputs p prog hn) where
  encrypt := (program p prog).encrypt
  time := (algorithms p prog hn).time.encrypt
  ok := seal_correct S H W (program p prog) (algorithms p prog hn).encrypt

end Proofs.BeeKEM.Security.ScalarTransfer.Product

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open KeyLaw (fixed fixed_time readBits readBits_ofFn)

variable {R : ℕ → Suite} {bits copies D N L : ℕ → ℕ}
    {S : Setup R bits} {n b : ℕ}

def fill (width : ℕ) (w : Word) :=
  Fields.pair w (List.replicate (width - (2*w.length+1)) false)

def put (n b : ℕ) (w : Word) : Tail n b :=
  vector n b (readBits (n*b) (fill (n*b) w))

theorem fixed_eq {w : Word} {m : ℕ} (h : w.length = m) : fixed m w = w := by
  subst m
  have eq : List.ofFn w.get = w := List.ofFn_get w
  unfold fixed
  rw [show readBits w.length w = w.get from by
    conv_lhs => arg 2; rw [← eq]
    exact readBits_ofFn _]
  exact eq

theorem read (w : Word) (hb : 0 < b) (room : 2*w.length+1 ≤ n) :
    Fields.left (tailWord n b (put n b w)) = w := by
  have fits := room.trans (Nat.le_mul_of_pos_right n hb)
  have size : (fill (n*b) w).length = n*b := by
    simp only [fill, Fields.pair, frame, length_encProd, encBits_apply, List.length_replicate]
    omega
  change Fields.left (List.ofFn ((vector n b).symm (vector n b _))) = _
  rw [Equiv.symm_apply_apply]
  change Fields.left (fixed (n*b) (fill (n*b) w)) = _
  rw [fixed_eq size, fill, Fields.left_pair]

theorem empty (w : Word) (n : ℕ) : tailWord n 0 (put n 0 w) = [] := by
  change List.ofFn ((vector n 0).symm (put n 0 w)) = _
  apply List.eq_nil_of_length_eq_zero
  simp

theorem put_time {A : Type} {e : A ↪ Word} {w : A → Word} {n b : A → ℕ}
    (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e encUnary)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => tailWord (n a) (b a) (put (n a) (b a) (w a))) e encBits := by
  have width := unary_mul' hn hb
  have first := unary_add' (unary_mul' (.const 2) (length_bits_comp hw)) (.const 1)
  have pad := (bitsReplicate false).comp (unary_sub' width first)
  have framed := Fields.pair_time hw pad
  refine (fixed_time width framed).of_enc_eq fun a => ?_
  change encBits (List.ofFn ((vector (n a) (b a)).symm (vector (n a) (b a) _))) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable {write : ∀ z, Packet (R z) (D z) (N z) → Word}
    {seed : ∀ z, Bits (L z) → Seed (R z) (D z) (N z)}
    {run : ℕ × Word × Word → Word}

theorem space (hb : ComputableInPolyTime bits encUnary encUnary)
    (hl : ComputableInPolyTime L encUnary encUnary)
    (time : ComputableInPolyTime run (encProd encUnary (encProd encBits encBits)) encBits) :
    ∃ n, ComputableInPolyTime n encUnary encUnary ∧
      ∀ z (x : Bits (bits z)) (t : Bits (L z)),
        2*(run (z,List.ofFn x,List.ofFn t)).length+1 ≤ n z := by
  obtain ⟨c,d,h⟩ := time.polyBounded_length.exists_le
  let n := fun z => 2 * (c * (2*z+1+(2*bits z+1+L z)+1)^d) + 1
  refine ⟨n,?_,?_⟩
  · unfold n
    fun_prop
  intro z x t
  have e := h (z,List.ofFn x,List.ofFn t)
  simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
    List.length_ofFn] at e
  exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 e)

def make (bits copies : ℕ → ℕ)
    (seed : ∀ z, Bits (L z) → Seed (R z) (D z) (N z))
    (write : ∀ z, Packet (R z) (D z) (N z) → Word) (z : ℕ) :
    Payload (R z) (copies z) (bits z) where
  D := D z
  N := N z
  length := L z
  seed := seed z
  write := fun packet => put (copies z) (bits z) (write z packet)

variable (hb : ComputableInPolyTime bits encUnary encUnary)
    (hl : ComputableInPolyTime L encUnary encUnary)
    (time : ComputableInPolyTime run (encProd encUnary (encProd encBits encBits)) encBits)
    (ok : ∀ z x (t : Bits (L z)), run (z,message S z x,List.ofFn t) =
      write z (row (seed z t) x))

include hb hl time ok in
theorem choose :
    ∃ n : ℕ → ℕ, ComputableInPolyTime n encUnary encUnary ∧
      ∀ z x (t : Bits (L z)), 2*(write z (row (seed z t) x)).length+1 ≤ n z := by
  obtain ⟨n,hn,room⟩ := space hb hl time
  refine ⟨n,hn,fun z x t => ?_⟩
  rw [← ok z x t]
  exact room z (S.e z x) t

def program (hn : ComputableInPolyTime copies encUnary encUnary) :
    Payload.Program S (make bits copies seed write) where
  length := hl
  encode a := tailWord (copies a.1) (bits a.1) (put (copies a.1) (bits a.1) (run a))
  time := put_time (hn.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits)))
    (hb.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))) time
  correct z x t := congrArg (fun w => tailWord (copies z) (bits z)
    (put (copies z) (bits z) w)) (ok z x t)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Product (Payload tailWord)
open Product

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

abbrev bundle (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) :
    ∀ z, Payload (P z) (copies z) (bits z) :=
  Padding.make (L := tapeLength S D N) (D := D) (N := N) bits copies
    (fun z ↦ source S z (D z) (N z)) (fun z ↦ write S W z)

theorem bundle_eq (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) (z : ℕ) :
    bundle S W D N copies z =
      Record.payload (D := D z) (N := N z)
        (fun u ↦ ((S.pairs z).run u).value) (fun u ↦ ((S.coins z).run u).value)
        (fun a ↦ Padding.put (copies z) (bits z) (write S W z a)) := rfl

theorem choose (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ∃ n : ℕ → ℕ, ComputableInPolyTime n encUnary encUnary ∧
      ∀ z x (t : Tape S z (D z) (N z)),
        2 * (write S W z (row (source S z (D z) (N z) t) x)).length + 1 ≤ n z :=
  Padding.choose (D := D) (N := N) (seed := fun z ↦ source S z (D z) (N z))
    (write := fun z ↦ write S W z) p.size.secret (hl p hD hN) (time p hD hN) (ok p D N)

def program (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary) :
    Payload.Program S (bundle S W D N copies) :=
  Padding.program (D := D) (N := N) (seed := fun z ↦ source S z (D z) (N z))
    (write := fun z ↦ write S W z) p.size.secret (hl p hD hN) (time p hD hN) (ok p D N) hn

theorem read (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) (z : ℕ)
    (a : Packet (P z) (D z) (N z)) (hb : 0 < bits z)
    (room : 2 * (write S W z a).length + 1 ≤ copies z) :
    Fields.left (tailWord (copies z) (bits z) ((bundle S W D N copies z).write a)) =
      write S W z a :=
  Padding.read (write S W z a) hb room

theorem empty (S : Setup P bits) (W : Wire P) (D N copies : ℕ → ℕ) (z : ℕ)
    (a : Packet (P z) (D z) (N z)) (hb : bits z = 0) :
    tailWord (copies z) (bits z) ((bundle S W D N copies z).write a) = [] := by
  change tailWord (copies z) (bits z) (Padding.put (copies z) (bits z) (write S W z a)) = []
  rw [hb, Padding.empty]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits m q r D N : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem qualify (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W D N copies
      let prog := Record.Machine.program p hD hN hn
      let p' := inputs p prog hn
      ∃ _box : Boxes p',
        (∀ z x (t : Record.Machine.Tape S z (D z) (N z)),
          2 * (Record.Machine.write S W z
            (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z) ∧
        HKR (setup S H) (wire S H W) ∧
        SingleCPA (setup S H) (wire S H W) ∧
        Negligible (setup S H).honestError := by
  obtain ⟨copies,hn,room⟩ := Record.Machine.choose p hD hN
  let H := Record.Machine.bundle S W D N copies
  let prog := Record.Machine.program p hD hN hn
  exact ⟨copies,hn,boxes p prog hn,room,KeyLaw.product_hkr H p hn hk,
    Slice.singleCPA H p se hn,honestError S H (PPT.Frontier.bounded hn) err⟩

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

end
