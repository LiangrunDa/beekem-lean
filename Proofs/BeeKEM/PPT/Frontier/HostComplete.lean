module

public import Proofs.BeeKEM.PPT.Frontier.HostBudget
public import Proofs.BeeKEM.PPT.Frontier.HostProof
public import Proofs.BeeKEM.PPT.Frontier.ClientGame

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

variable {L : Nat → Nat} {p : Inputs S W m q r} {flex : Bool}
    {t : Ticket m q r L} {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)} {w : Word}

theorem Matches.serves (ok : Matches p flex t v R w) (b : Boxes p)
    {space : Nat → Nat} (poly : PolynomiallyBounded space)
    (bound : ∀ x, budget p b flex x ≤ space (replaySize x)) :
    t.Serves S (flavor S flex t.z) v R W (format S W m q flex) w
      ⟨system p b flex, system_time p b flex, space, poly⟩ := by
  refine ⟨rfl, ok.boot b, ok.call b, ?_, ?_⟩
  · intro s i log win _ _ guess
    exact finish_value W t.z (q t.z) s i log win guess
  · intro s i log win prior len
    exact (ok.size b prior len).trans (bound _)

theorem raw (p : Inputs S W m q r) (b : Boxes p) :
    ∃ u : Server, RawServer p (channel S W m) (historyHost W m q) u := by
  obtain ⟨space,poly,bound⟩ := polynomial_space p b false
  refine ⟨⟨system p b false,system_time p b false,space,poly⟩,?_⟩
  intro L t ps side vs us R
  exact (Matches.raw p t ps side vs us R).serves b poly bound

theorem flexible (p : Inputs S W m q r) (b : Boxes p) :
    ∃ u : Server, FlexServer p (channel S W m) (historyHost W m q) u := by
  obtain ⟨space,poly,bound⟩ := polynomial_space p b true
  refine ⟨⟨system p b true,system_time p b true,space,poly⟩,?_⟩
  intro L t ps side aux vs ks R
  exact (Matches.flexible p t ps side aux vs ks R).serves b poly bound

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
