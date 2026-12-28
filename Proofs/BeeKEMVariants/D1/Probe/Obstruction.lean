module

public import Proofs.BeeKEMVariants.D1.Probe.Limits
public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineStation
public import Proofs.BeeKEMVariants.D1.History.LocalShared
public import Proofs.BeeKEMVariants.D1.Transport.ProbeLimit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

open Finset
variable {d k s q L : ℕ} {A V : Type}

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalShared ProbeLimit

variable {B c u w : ℕ} {X : Type} [Fintype A] [Fintype V]

theorem no_layout (eq : B = scale q u w c)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B q ^ c)
    (writes : s ≤ u * B ^ 4) :
    ¬ Nonempty (Layout (B^4) (6*q+3) s q A V) := by
  rintro ⟨m⟩
  have big : 10 * (q+1) ≤ B := by unfold scale at eq;omega
  have hd : 0 < B ^ 4 := Nat.pow_pos (by omega)
  have : NeZero (2*s+1) := ⟨by omega⟩
  exact polynomial eq writes size (limits (L:=2*s+1) m hd (by omega))

variable [DecidableEq A]

theorem no_budget (eq : B = scale q u w c)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B q ^ c)
    (writes : s ≤ u * B ^ 4) (m : Machine (B^4) (6*q+3) A V X) :
    ¬ m.Uses s q (query (B^4) (6*q+3)) :=
  fun h ↦ no_layout eq size writes ⟨Station.ofTotal h⟩

theorem no_device (eq : B = scale q u w c)
    (size : Fintype.card A * Fintype.card V ≤ 2 ^ w * rows B q ^ c)
    (p : Station.Device (B^4) (6*q+3) A V X)
    (rep : Ledger.State (Station.User (B^4) (6*q+3)) → (A → V) → Prop) :
    ¬ Station.Implements p rep u q :=
  fun h ↦ no_layout eq size (Nat.mul_comm _ _).le ⟨h.layout⟩

end BeeKEMVariants.Dynamic.Probe
