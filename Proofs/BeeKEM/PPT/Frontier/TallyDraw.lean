module

public import Proofs.BeeKEM.PPT.Frontier.TallyTicket

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Sampler.Bucket (half)

variable {m q N : Nat → Nat}

private theorem seats_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (fun z ↦ Copies.seats (m z) (q z)) encUnary encUnary :=
  unary_add' (unary_add' hm (.const 1)) (unary_add' hq (.const 1))

private theorem offset_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) :
    ComputableInPolyTime (offsetBits m q) encUnary encUnary :=
  binary_clog_two.comp (unary_to_binary.comp (unary_add' (seats_time hm hq) (.const 1)))

theorem width_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (width m q N) encUnary encUnary :=
  unary_add' (.const 1) (unary_add' (offset_time hm hq) hN)

private def sample (m q N : Nat → Nat) (f : Bool → Reader) : Reader := fun x ↦
  let z := x.1.1.1
  let seats := Copies.seats (m z) (q z)
  let block := 2^(offsetBits m q z + N z)
  let v := ofBits x.2
  let d := v % block
  let a := d / 2^(N z)
  let t := BitString.lowBits (N z) (d % 2^(N z))
  let pos := Copies.pack m q z x.1.1.2 (min seats a)
  let input := (((z,pos),x.1.2),t)
  if a < seats then if v / block = 0 then f true input else !(f false input) else false

private theorem sample_time (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) (f : Bool → Reader)
    (fast : ∀ b, Efficient (f b)) : Efficient (sample m q N f) := by
  unfold Efficient at fast ⊢
  have req := ComputableInPolyTime.fst (encProd (encProd encUnary encUnary) encBits) encBits
  have tape := ComputableInPolyTime.snd (encProd (encProd encUnary encUnary) encBits) encBits
  have z := req.fst'.fst'
  have seats := (seats_time hm hq).comp z
  have n := hN.comp z
  have tail := binary_two_pow.comp n
  have block := binary_two_pow.comp (unary_add' ((offset_time hm hq).comp z) n)
  have v := bitsToNat.comp tape
  have d := binary_mod' v block
  have a := binary_div' d tail
  have t := Source.low_time.comp (n.prod (binary_mod' d tail))
  have pos := unary_add' (unary_mul' req.fst'.snd' seats) (binary_min_unary' seats a)
  have input := ((z.prod pos).prod req.snd').prod t
  have dir := (binary_div' v block).decide_eq' (.const 0)
  have ok := binary_lt' a (unary_to_binary.comp seats)
  exact ok.ite_decide (dir.ite_decide ((fast true).comp input)
    (bool_not.comp ((fast false).comp input))) (.const false)

private theorem split_join (r s : Nat → Nat) (z : Nat)
    (t : Fin (count r z)) (j : Fin (count s z)) :
    (Extra.join r s z (t,j)).val / 2^(s z) = t.val ∧
    (Extra.join r s z (t,j)).val % 2^(s z) = j.val := by
  have h := (Extra.join r s z).symm_apply_apply (t,j)
  exact ⟨congrArg (fun u ↦ u.1.val) h,congrArg (fun u ↦ u.2.val) h⟩

theorem draw (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) (f : Bool → Reader)
    (fast : ∀ b, Efficient (f b)) :
    ∃ g : Reader, Efficient g ∧ ∀ (z k : Nat) (w : Word) (b : Fin 2)
      (a : Fin (half (Copies.seats (m z) (q z)))) (t : Fin (Phase.Private.count N z)),
      g (((z,k),w),toss (ticket m q N z b a t)) =
        if a.val < Copies.seats (m z) (q z) then
          if b.val = 0 then f true (((z,Copies.pack m q z k a.val),w),toss t)
          else !(f false (((z,Copies.pack m q z k a.val),w),toss t))
        else false := by
  refine ⟨sample m q N f,sample_time hm hq hN f fast,?_⟩
  intro z k w b a t
  let u := ticket m q N z b a t
  let j := Extra.join (offsetBits m q) N z (a,t)
  have val : ofBits (toss u) = u.val := by
    rw [toss,rank_word,Equiv.apply_symm_apply]
  have out : u.val / 2^(offsetBits m q z + N z) = b.val ∧
      u.val % 2^(offsetBits m q z + N z) = j.val :=
    split_join (fun _ ↦ 1) (Extra.width (offsetBits m q) N) z b j
  have inner : j.val / 2^(N z) = a.val ∧ j.val % 2^(N z) = t.val :=
    split_join (offsetBits m q) N z a t
  change sample m q N f (((z,k),w),toss u) = _
  simp only [sample,val,out.1,out.2,inner.1,inner.2]
  rw [word_rank (w := N z) t]
  split
  · rename_i lt
    rw [min_eq_right lt.le]
    rfl
  · rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
