module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FairRows

open IdealSecret Live.Wide.Select
open Lottery.AddressSampler (rank)
open Lottery.Retry (hits)

theorem dense {n : Nat} (p : Fin (2^n) → Bool) (F : Finset (Fin n)) (v : Bits n)
    (ok : ∀ w : Bits n, (∀ i ∈ F, w i = v i) → p (rank n w) = true) :
    Lottery.Retry.Dense (2^F.card) p := by
  let force (w : Bits n) : Bits n := fun i ↦ if i ∈ F then v i else w i
  have hit (w : Bits n) : rank n (force w) ∈ hits p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok _ (fun i hi ↦ ite_eq_left hi)⟩
  let save : Bits n → (↥F → Bool) × ↥(hits p) :=
    fun w ↦ (fun i ↦ w i.val, ⟨rank n (force w), hit w⟩)
  have inj : Function.Injective save := by
    intro u w eq
    funext i
    by_cases hi : i ∈ F
    · exact congrFun (congrArg Prod.fst eq) ⟨i, hi⟩
    · have same : force u = force w :=
        (rank n).injective (congrArg (fun x ↦ x.2.val) eq)
      simpa only [force, ite_eq_right hi] using congrFun same i
  simpa only [Lottery.Retry.Dense, Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective save inj

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FairRows
