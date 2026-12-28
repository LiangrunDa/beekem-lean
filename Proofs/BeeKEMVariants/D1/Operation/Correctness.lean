module

public import Proofs.BeeKEMVariants.D1.Security
public import Proofs.BeeKEMVariants.D1.Operation.Station

@[expose] public section

noncomputable section

namespace BeeKEMVariants.D1
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier
open BeeKEMVariants.Dynamic
open scoped ENNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) {A : ℕ → Type} (C : D1Port.Family P bits m r A)
    (z k : ℕ)

abbrev Tapes (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) :=
  Bits (r z) × (Fin (D1Bounds.Q q z) → Bits (bits z)) ×
    Embedding.Draws S z (D1Bounds.B q m z)

def prefixAt (w : ℕ → Bool) (o : Tapes S m q r z) :=
  Play.station p z (Stage.anchorAt m z) (C z o.1) o.2.2 k w o.2.1

theorem correctness (w : ℕ → Bool) (o : Tapes S m q r z) :
    (game p z).run (player (q := q) C z) k w o =
      Play.observed (prefixAt p C z k w o (D1Bounds.Q q z)) (C z o.1) ∧
    ∀ j ≤ D1Bounds.Q q z, D1Correct.Correct p z k (Recover.lane S z o.2.2)
      (prefixAt p C z k w o j).1 := by
  rcases o with ⟨u,g,X⟩
  constructor
  · refine (Play.Tape.run_eq
      (Play.diagramAt (Ω := Bits (r z)) p z (Stage.anchorAt m z) (D1Bounds.Q q z))
      (fun s ↦ s.idx.state.hist.dag) (fun _ _ ↦ rfl) (Play.strategy z (D1Bounds.Q q z) (C z)) k w u g X).trans ?_
    exact Play.output_eq p z (Stage.anchorAt m z) (C z u) X k w g
  exact Play.direct p z (Stage.anchorAt m z) (C z u) X k w g

end BeeKEMVariants.D1
end
