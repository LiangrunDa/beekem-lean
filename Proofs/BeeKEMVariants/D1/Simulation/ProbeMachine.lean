module

public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineLegal
public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineIndexed
public import Proofs.BeeKEMVariants.D1.Simulation.ProbeMachineBanks

@[expose] public section

namespace BeeKEMVariants.Dynamic.Probe

variable {d k s q c : ℕ} {A V X : Type}

namespace Station

variable {P R : Type} [DecidableEq A] [Fintype R]

theorem permission (y : Bits d) (f : Row d k) (b : Bits k) :
    permitted d k y f b ↔ D1LocalShared.query d k y f b :=
  (permitted_iff y f b).trans (D1LocalShared.query_iff d k y f b).symm

noncomputable def ofCached {m : Cached d k A V X P}
    (h : m.Uses s q (D1LocalShared.query d k)) (encode : P ↪ (R → V)) :
    Layout d k (s + Fintype.card R) (q + Fintype.card R) (A ⊕ R) V :=
  h.layout encode (D1LocalShared.query_iff d k)

noncomputable def ofIndexed {m : Indexed d k A V X P}
    (h : m.Uses s q (D1LocalShared.query d k)) (encode : P ↪ (R → V)) :
    Layout d k (s + Fintype.card R) (q + Fintype.card R) (A ⊕ R) V :=
  h.layout encode (D1LocalShared.query_iff d k)

noncomputable def ofBanks {K : P → Type} {bank : (i : P) → Machine d k A V (K i)}
    {pick : Bits d → P} (h : Banks.Uses bank pick s q (D1LocalShared.query d k))
    (encode : P ↪ (R → V)) :
    Layout d k (s + Fintype.card R) (q + Fintype.card R) (A ⊕ R) V :=
  h.layout encode (D1LocalShared.query_iff d k)

end Station

end BeeKEMVariants.Dynamic.Probe
