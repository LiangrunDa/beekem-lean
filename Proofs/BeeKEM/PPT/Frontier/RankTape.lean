module

public import Proofs.BeeKEM.PPT.Frontier.RankRule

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

abbrev bitsFor (m q : Nat → Nat) (z : Nat) := width (m z) (q z)

abbrev tape (m q r N : Nat → Nat) := Extra.width r (Sampler.bitsFor (bitsFor m q) N)

abbrev draw (m q r N : Nat → Nat) (z : Nat) (a : Fin (Phase.Private.count (tape m q r N) z))
    (j : Fin (N z)) :=
  finFunctionFinEquiv.symm (Sampler.ticket r (bitsFor m q) N z a.val).2 j

variable {R : Rule m q}

def samples (r N : Nat → Nat) (u : Selects d R) : Records.Criteria m q (tape m q r N) :=
  fun z k a i t ↦ ∃ j, u.trial z k i t (draw m q r N z a j) = true

def repeatRule (r : Nat → Nat) (R : Rule m q) : Records.Criteria m q r :=
  fun z k _ ↦ R z k

def budget (d : Nat → Nat) (z : Nat) := 4 * d z

theorem budget_pos (pos : ∀ z, 0 < d z) (z : Nat) : 0 < budget d z :=
  Nat.mul_pos (by decide) (pos z)

abbrev extra (m q d : Nat → Nat) := Sampler.budget (bitsFor m q) (budget d)

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
