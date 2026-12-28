module

public import Proofs.BeeKEM.Security.PhaseAutoMixed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L d : Nat → Nat}
    {J : Cuts q N} {U : Tagged P X bits m q N L}

def PrefixOnly (J : Cuts q N) (U : Tagged P X bits m q N L) : Prop :=
  ∀ z k i (p : Fin ((J z).left i) → Bits (bits z)) (s t : Fin (q z+1) → Bits (bits z)),
    let a := serial i (overwrite s p)
    let b := serial i (overwrite t p)
    U.menu z k a = U.menu z k b ∧ U.initial z k a = U.initial z k b ∧
      U.look z k a = U.look z k b

theorem PrefixOnly.constant (J : Cuts q N)
    (ok : ∀ z k a b, U.menu z k a = U.menu z k b ∧ U.initial z k a = U.initial z k b ∧
      U.look z k a = U.look z k b) : PrefixOnly J U :=
  fun z k _ _ _ _ ↦ ok z k _ _

theorem PrefixOnly.stage (J : Cuts q N)
    (ok : ∀ z k i s t, U.menu z k (serial i s) = U.menu z k (serial i t) ∧
      U.initial z k (serial i s) = U.initial z k (serial i t) ∧
      U.look z k (serial i s) = U.look z k (serial i t)) : PrefixOnly J U :=
  fun z k i _ _ _ ↦ ok z k i _ _

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem PrefixOnly.same (ok : PrefixOnly J U) (z k : Nat) (i : Fin (N z))
    (s t : Fin (q z+1) → Bits (bits z)) :
    mixedMiss J U hh K e f A z k i s = mixedMiss J U hh K e f A z k i t := by
  ext ω
  obtain ⟨menu,initial,look⟩ := ok z k i (fun j ↦ ω.2 j.val) s t
  simp only [mixedMiss,provided,Set.mem_ofPred_eq,menu,initial,look]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

theorem PrefixOnly.average (ok : PrefixOnly J U) (z k : Nat)
    (s : Fin (q z+1) → Bits (bits z)) :
    averageScored J U hh K e S f A z k =
      mean (fun i ↦ mixedRate J U hh K e S f A z k i s) := by
  rw [averageScored_eq]
  apply congrArg mean
  funext i
  have same (r) : mixedRate J U hh K e S f A z k i r = mixedRate J U hh K e S f A z k i s :=
    by rw [mixedRate,mixedRate,ok.same hh K e f A z k i r s]
  rw [show (fun r ↦ mixedRate J U hh K e S f A z k i r) = fun _ ↦
    mixedRate J U hh K e S f A z k i s from funext same]
  simp

variable (J U)

local notation "Ω" => fun z ↦ Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))
local notation "ν" => fun z ↦ law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))

theorem averageScored_le_bad (z k : Nat) (bad : Fin (N z) → Set (Ω z))
    (ok : ∀ i s ω, ω ∉ bad i → Game.Accept k true (mixedRun J hh K e f A z k i ω) →
      provided J U hh K e f A z k i s ω) :
    averageScored J U hh K e S f A z k ≤ mean (fun i ↦ (ν z).real (bad i)) := by
  rw [averageScored_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  have le (s) : mixedRate J U hh K e S f A z k i s ≤ (ν z).real (bad i) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun ω miss ↦ by_contra fun h ↦ miss.2 (ok i s ω h miss.1)
  refine (integral_mono Integrable.of_finite (integrable_const ((ν z).real (bad i)))
    le).trans_eq ?_
  simp

variable {J U hh K e f A S}

theorem RareScored.of_original
    (bad : ∀ z : Nat, Nat → Fin (N z) → Set (Ω z))
    (ok : ∀ z k, 1 ≤ k → ∀ i s ω, ω ∉ bad z k i →
      Game.Accept k true (mixedRun J hh K e f A z k i ω) →
      provided J U hh K e f A z k i s ω)
    (rare : UniformSmall (Residual.magnitude fun z k ↦ mean (fun i ↦ (ν z).real (bad z k i)))) :
    RareScored J U hh K e S f A := by
  refine UniformSmall.mono rare fun z k hk ↦ ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (averageScored_nonneg J U hh K e S f A z k)]
  exact (averageScored_le_bad J U hh K e f A S z k (bad z k) (ok z k hk)).trans
    (le_abs_self _)

end Proofs.BeeKEM.Security.Live.Phase.Auto
