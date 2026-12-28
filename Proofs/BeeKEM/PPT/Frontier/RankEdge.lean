module

public import Proofs.BeeKEM.PPT.Frontier.RankCollect
public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierSecure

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

open Levels.Family Levels.Family.Disclosure.Reads

theorem leftOut_iff (m q d : Nat → Nat) :
    RealIff q (leftOut m q d) (Many.someSlot (CountTests.residual m q d)) := by
  intro z k _ _ t run
  simp only [leftOut,Each,Many.someSlot]
  constructor
  · rintro ⟨_,no⟩
    push Not at no
    obtain ⟨i,hit,fail⟩ := no
    have present := Native.present_of_hit run hit
    refine ⟨i,hit,?_⟩
    by_cases full : Cuts.Full (Varying.positive q z) k i t
    · exact .inr ⟨present,full,(Cuts.total_le run hit full).trans (Density.touched_bound run hit),
        lt_of_not_ge (fun le ↦ fail ⟨full,le⟩)⟩
    exact .inl ⟨present,full⟩
  rintro ⟨i,hit,fail⟩
  refine ⟨hit.1,fun good ↦ ?_⟩
  rcases fail with ⟨_,no⟩|⟨_,_,_,high⟩
  · exact no (good i hit).1
  exact high.not_ge (good i hit).2

theorem fee_pos (q : Nat → Nat) (e z : Nat) : 0 < FrontierBound.budget q e z :=
  Nat.pow_pos (Nat.succ_pos _)

theorem fee_time (sz : Sizes S m q r) (e : Nat) :
    ComputableInPolyTime (FrontierBound.budget q e) encUnary encUnary := by
  unfold FrontierBound.budget
  induction e with
  | zero => simpa only [pow_zero] using
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1)
  | succ e ih =>
    simp only [pow_succ]
    exact unary_mul' ih (unary_add' sz.queries (.const 1))

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
