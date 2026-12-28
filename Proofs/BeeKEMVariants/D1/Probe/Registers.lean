module

public import Proofs.BeeKEMVariants.D1.Probe.Obstruction
public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineRegisters

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared ProbeLimit

variable {B c u w : ℕ} {X : Type} [Fintype A] [Fintype V] [DecidableEq A]

theorem no_cached {R P : Type} [Fintype R] (e : P ↪ (R → V))
    (eq : B = scale (q+Fintype.card R) u w c)
    (size : (Fintype.card A + Fintype.card R) * Fintype.card V ≤
      2 ^ w * rows B (q+Fintype.card R) ^ c)
    (cap : s + Fintype.card R ≤ u * B^4)
    (m : Cached (B^4) (6*(q+Fintype.card R)+3) A V X P) :
    ¬ m.Uses s q (query (B^4) (6*(q+Fintype.card R)+3)) := by
  intro h
  refine no_layout (A:=A ⊕ R) (V:=V) eq ?_ cap ⟨h.layout e (query_iff _ _)⟩
  rwa [Fintype.card_sum]

end BeeKEMVariants.Dynamic.Probe
