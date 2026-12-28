module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Lottery.AddressSampler (rank)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def breadth (m : Nat → Nat) := fun z ↦ m z + 1

def codeMask {M : Nat} (f : User M → Bool) : Fin (2^(M+1)) := rank (M+1) f

theorem codeMask_value (m : Nat → Nat) (z : Nat) (f : User (m z) → Bool) :
    toss (r := breadth m) (z := z) (codeMask f) = List.ofFn f := by
  exact congrArg List.ofFn ((rank (m z + 1)).symm_apply_apply f)

def single (m q r : Nat → Nat) : Moving.Plans m q (fun _ ↦ 1) (Extra.width r (breadth m)) :=
  fun z _ a _ ↦
    let d := ((Extra.join r (breadth m) z).symm a).2
    ⟨fun _ ↦ ⟨(rank (breadth m z)).symm d, fun _ _ ↦ true, fun _ _ _ _ ↦ rfl⟩,
      fun _ _ ↦ false⟩

theorem take_extra (r s : Nat → Nat) (z : Nat)
    (v : Fin (Phase.Private.count (Extra.width r s) z)) :
    (toss v).take (s z) = toss (r := s) (z := z) ((Extra.join r s z).symm v).2 := by
  obtain ⟨⟨a,d⟩,rfl⟩ := (Extra.join r s z).surjective v
  rw [Equiv.symm_apply_apply, ← Notice.toss_join (s := s)]
  exact List.take_left' (by rw [toss,List.length_ofFn])

def single_print (p : Inputs S W m q r) : Moving.Printed (single m q r) where
  count := .const 1
  initial x := x.1.1.2.take (breadth m x.1.1.1.1)
  initTime := by
    have card := ComputableInPolyTime.fst Layers.cardEncoding encUnary
    exact take_time card.fst'.snd'
      (unary_add' (p.size.members.comp card.fst'.fst'.fst') (.const 1))
  initValue t _ := take_extra r (breadth m) t.z t.a
  read x := bitTab (q x.1.1.1.1.1 + 1) (fun _ ↦ true)
  readTime := by
    have arg := ComputableInPolyTime.fst Moving.labelEnc encBits
    exact bitTab_time (f := fun _ _ ↦ true)
      (unary_add' (p.size.queries.comp arg.fst'.fst'.fst'.fst') (.const 1)) (.const true)
  readValue _ _ _ _ := bitTab_value (fun _ ↦ rfl)
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

theorem single_mask (m q r : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (f : User (m z) → Bool) (l : Fin 1) :
    ((Notice.branch (single m q r) z k a i (codeMask f)).policy l).initial = f := by
  simp only [Notice.branch,single,Equiv.symm_apply_apply]
  exact (rank (m z + 1)).symm_apply_apply f

theorem single_rows (m q r : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (f : User (m z) → Bool) (l : Fin 1) (t : Transcript (User (m z))) :
    (((Notice.branch (single m q r) z k a i (codeMask f)).policy l).atLog t).row =
      fun _ ↦ true := rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
