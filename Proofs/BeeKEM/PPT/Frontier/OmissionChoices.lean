module

public import Proofs.BeeKEM.PPT.Frontier.OmissionBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Omission

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Polar Polar.Tuples

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def keep (q r : Nat → Nat) (d : Nat) (B : Finset (Fin d)) :
    Flags (Extra.width r (size q d)) :=
  fun z a ↦ Finset.range (q z+1) \ chosen q r d B z a

theorem keep_fast (p : Inputs S W m q r) (d : Nat) (B : Finset (Fin d)) :
    Fast (Extra.width r (size q d)) (keep q r d B) := by
  obtain ⟨f,hf,test⟩ := chosen_fast p d B
  refine ⟨fun x ↦ decide (x.2 < q x.1.1 + 1) && !f x,?_,?_⟩
  · have c := ComputableInPolyTime.fst (encProd encUnary encBits) encUnary
    have i := ComputableInPolyTime.snd (encProd encUnary encBits) encUnary
    have valid := unary_lt' i (unary_add' (p.size.queries.comp c.fst') (.const 1))
    exact bool_and' valid (bool_not.comp hf)
  intro z a i
  simp only [keep,Finset.mem_sdiff,Finset.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,test]

theorem keep_sub (q r : Nat → Nat) (d : Nat) (B : Finset (Fin d)) (z : Nat)
    (a : Fin (Phase.Private.count (Extra.width r (size q d)) z)) :
    keep q r d Finset.univ z a ⊆ keep q r d B z a :=
  Finset.sdiff_subset_sdiff_right (Finset.range (q z+1))
    (subset_choice (q z) d (Extra.unpack r (size q d) z a.val).2.val B)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Omission
