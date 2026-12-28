module

public import Proofs.BeeKEM.PPT.Frontier.IntakeSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Live Live.Wide Live.Wide.Select Oracle
open Phase.Learning.Meter (Generator Primitive)

private theorem address_hit {R h : Nat} (i : Fin R) (l : Fin (2*h)) :
    ∃ a, (RandomBits.address R h).get a = (i.val,l.val) := by
  have pos : ¬ (R = 0 ∨ h = 0) := by
    have hi := i.isLt
    have hl := l.isLt
    omega
  rw [RandomBits.address,dite_eq_right pos]
  refine ⟨finProdFinEquiv (i,l),?_⟩
  simp only [Generator.get,Equiv.symm_apply_apply]

private theorem move_address {α : Type} {A : Generator Flex.Machine.Address} {B : Generator α}
    {w : Fin (A.both B).width} {t : Flex.Machine.Address × α} {R h : Nat}
    (eq : (A.both B).get w = t) (i : Fin R) (ok : t.1.2 < 2*h) :
    ∃ j, ((RandomBits.address R h).both B).get j = ((i.val,t.1.2),t.2) := by
  obtain ⟨a,ha⟩ := address_hit (h := h) i ⟨t.1.2,ok⟩
  let b := (finProdFinEquiv.symm w : Fin A.width × Fin B.width).2
  have hb : B.get b = t.2 := congrArg Prod.snd eq
  refine ⟨finProdFinEquiv (a,b),?_⟩
  simp only [Generator.get,Generator.both,Equiv.symm_apply_apply]
  exact Prod.ext ha hb

variable {P : Nat → Suite} (T : Primitive P) (bits m q h Q R : Nat → Nat) (z : Nat)
    (M : Order (m z) (q z) (h z))

theorem key_readdress (w : Fin (rawKey T bits m q h Q z).width) (i : Fin (R z))
    (ok : ((rawKey T bits m q h Q z).get w).1.2 < 2 * h z) :
    let t := (rawKey T bits m q h Q z).get w
    let B := rawKey T bits m q h R z
    ∃ j, B.get j = ((i.val,t.1.2),(keySwap M t).2) := by
  obtain ⟨e,swap⟩ := key_perm T bits m q h Q z M
  have eq := swap w
  simp only [rawKey,RandomBits.keySamples] at eq
  exact move_address eq i ok

theorem enc_readdress (w : Fin (rawEnc T bits m q h Q z).width) (i : Fin (R z))
    (ok : ((rawEnc T bits m q h Q z).get w).1.2 < 2 * h z) :
    let t := (rawEnc T bits m q h Q z).get w
    let B := RandomBits.cipherSamples T (RandomBits.tagged T bits m q h) R h (sizes m q h) z
    ∃ j, B.get j = ((i.val,t.1.2),(encSwap M t).2) := by
  obtain ⟨e,swap⟩ := enc_perm T bits m q h Q z M
  have eq := swap w
  simp only [RandomBits.cipherSamples] at eq
  exact move_address eq i ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
