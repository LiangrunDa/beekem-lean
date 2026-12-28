import Scratch.BeeKEMPPT.Research.global.ScalarCipher
import CslibFrontier.Tactic.RealizePPT

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def cell (C : PPT.Local) (z b c i : ℕ) (p : MessagePair Word)
    (ct keys coins : Word) (j : ℕ) : Word :=
  if j = i then ct else
  let m := if i ≤ j then p.msg₀ else p.msg₁
  C.encrypt (((z,part b j m),part b j keys),part c j coins)

def response (C : PPT.Local) (z n b c i : ℕ) (p : MessagePair Word)
    (ct keys coins tail : Word) : Word :=
  frame (encList encBits ((List.range (n+1)).map (cell C z b c i p ct keys coins)), tail)

variable {C : PPT.Local}

@[fun_prop] theorem response_time (time : ComputableInPolyTime C.encrypt
    (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBits) {α : Type} {e : α ↪ Word}
    {z n b c i : α → ℕ} {p : α → MessagePair Word} {ct keys coins tail : α → Word}
    (hz : ComputableInPolyTime z e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hp : ComputableInPolyTime p e (encMessagePair encBits))
    (ht : ComputableInPolyTime ct e encBits) (hk : ComputableInPolyTime keys e encBits)
    (hr : ComputableInPolyTime coins e encBits) (hd : ComputableInPolyTime tail e encBits) :
    ComputableInPolyTime
      (fun a => response C (z a) (n a) (b a) (c a) (i a) (p a) (ct a) (keys a) (coins a) (tail a))
      e encBits := by
  have base := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have slot := hi.comp base
  have eq := j.decide_eq' slot
  have le := binary_le' (unary_to_binary.comp slot) (unary_to_binary.comp j)
  have m := le.ite_decide ((encMessagePair_msg₀_polyTime hp).comp base)
    ((encMessagePair_msg₁_polyTime hp).comp base)
  have msg := part_time (hb.comp base) j m
  have key := part_time (hb.comp base) j (hk.comp base)
  have coin := part_time (hc.comp base) j (hr.comp base)
  have fresh := time.comp ((((hz.comp base).prod msg).prod key).prod coin)
  have one := eq.ite_decide (ht.comp base) fresh
  have all := mapWith one id' (unary_range' (unary_add' hn (.const 1)))
  have words : ComputableInPolyTime
      (fun a => encList encBits ((List.range (n a+1)).map
        (cell C (z a) (b a) (c a) (i a) (p a) (ct a) (keys a) (coins a)))) e encBits :=
    all.of_enc_eq fun _ => rfl
  exact frame_time.comp (words.prod hd)

variable {σ : Type} {R : ℕ → Suite} {bits copies m q r : ℕ → ℕ}
    {S : Setup R bits} {W : Wire R} {s : σ ↪ Word} {A : ℕ → Stage σ}

def finish (S : Setup R bits) (copies : ℕ → ℕ) (C : PPT.Local) (A : ℕ → Stage σ)
    (z : ℕ) (st : Saved σ) (ct : Word) : ProbComp Bool := do
  let k ← BitString.sampleList (headWidth (copies z) (bits z))
  let t ← BitString.sampleList (headWidth (copies z) (S.coins z).length)
  let u ← BitString.sampleList (copies z * bits z)
  (A z).guess st.2.2 (response C z (copies z) (bits z) (S.coins z).length st.1 st.2.1 ct k t u)

theorem finish_time (p : Inputs S W m q r)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool s A) :
    LastTime s (finish S copies p.program A) := by
  have hb := p.size.secret
  have hc := p.size.coins
  have last := hA.guess
  have ht := p.good.time.encrypt
  unfold LastTime state ThinCPA.words
  realize_ppt [finish, headWidth]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret

variable {n b : ℕ}

def shortPos (i : Addresses n) (j : Fin b) : Fin (headWidth n b) :=
  match i with
  | none => Fin.castAdd (n*b) j
  | some r => Fin.natAdd b (finProdFinEquiv (r, j))

theorem shortPos_val (i : Addresses n) (j : Fin b) :
    (shortPos i j).val = index i * b + j.val := by
  have h := position_val i j
  cases i <;> exact h

theorem tapes_get (x : Bits (headWidth n b)) (i : Addresses n) (j : Fin b) :
    tapes n b x i j = x (shortPos i j) := by
  cases i <;> rfl

theorem part_tape (x : Bits (headWidth n b)) (i : Addresses n) :
    part b (index i) (List.ofFn x) = List.ofFn (tapes n b x i) := by
  have h := Nat.mul_le_mul_right b (index_lt i)
  rw [← headWidth_eq n b, Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    omega
  intro k hk hk'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn, tapes_get]
  apply congrArg x
  apply Fin.ext
  rw [shortPos_val]

end Proofs.BeeKEM.Security.ScalarTransfer.Product
