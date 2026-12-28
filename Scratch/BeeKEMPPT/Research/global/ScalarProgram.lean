import Scratch.BeeKEMPPT.Research.matrix.KeySlotTime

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
