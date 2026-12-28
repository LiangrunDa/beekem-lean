module

public import Proofs.BeeKEM.PPT.Frontier.RankTape
public import Proofs.BeeKEM.PPT.Frontier.RankCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {S : Setup P bits} {W : Wire P}

abbrev cutCount (m q N : Nat → Nat) (z : Nat) := N z * ((m z+2)*(q z+2))

def parts (M Q n : Nat) :
    Fin (n * ((M+2)*(Q+2))) ≃ Fin n × (Fin (M+2) × Fin (Q+2)) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

def frozen (F : Mask M Q) : Adaptive.Policy M Q :=
  ⟨F.initial,fun _ ↦ F.row,fun _ _ _ _ ↦ rfl⟩

def tableAt (m q r N : Nat → Nat) (z : Nat) (a : Fin (Phase.Private.count (tape m q r N) z))
    (i : Wide.Slot (q z)) (l : Fin (cutCount m q N z)) : Mask (m z) (q z) :=
  let j := parts (m z) (q z) (N z) l
  mask i ((rank _).symm (draw m q r N z a j.1)) j.2.1 j.2.2

def plan (m q r N : Nat → Nat) :
    Moving.Plans m q (cutCount m q N) (tape m q r N) :=
  fun z _ a i ↦ {
    policy j := frozen (tableAt m q r N z a i j)
    test _ _ := false
  }

theorem matches_plan {R : Rule m q} (r N : Nat → Nat) (u : Selects d R) :
    Moving.Explains u.code (plan m q r N) (samples r N u) := by
  intro z k _ _ a i x run hit
  let E := parts (m z) (q z) (N z)
  have eq : R z k i x ↔ Moving.pass m q (tape m q r N) u.code z k a i x ∧
      Cuts.Full (Varying.positive q z) k i x := u.correct z k (toss a) i x run hit
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨accept,value⟩ := (u.trial_iff ..).mp hj
    obtain ⟨_,b,v,yes⟩ := (probe_covers (d z) _ run hit).mp (value hit)
    refine ⟨(eq.mp accept).1,E.symm (j,b,v),?_⟩
    change Covers (tableAt m q r N z a i (E.symm (j,b,v))) _ _ _ _
    unfold tableAt
    rw [show parts (m z) (q z) (N z) (E.symm (j,b,v)) = _ from E.apply_symm_apply _]
    exact yes
  rintro ⟨yes,l,good⟩
  have ok := eq.mpr ⟨yes,Cuts.full_of_cover run hit good⟩
  refine ⟨(E l).1,(u.trial_iff ..).mpr ⟨ok,fun _ ↦ (probe_covers (d z) _ run hit).mpr ?_⟩⟩
  exact ⟨(u.apt z k i x hit ok).2,(E l).2.1,(E l).2.2,good⟩

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
