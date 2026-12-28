module

public import Proofs.BeeKEM.Security.PhaseByKeyProject
public import Proofs.BeeKEM.Security.PhaseAutoMixed
public import Proofs.BeeKEM.Security.PhaseByKeyBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)

open Auto (serial Cuts mixedRun)

variable {P : Nat → Suite} {bits m q h N B : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (J : Cuts q N) (U : Tagged P bits m q h N B)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (z k : Nat) (i : Fin (N z)) (s : Fin (q z+1) → Bits (bits z))

local notation "G" => generate (m z) (q z) (h z) (hh z) (K z) (e z)
local notation "Ω" => Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))

def fixedMiss : Set Ω :=
  let d := serial i s
  Pack.Profile.projected (Pack.Keyed.Policy.profile (U z k d)) k G (f z) (A z) ((J z).left i) ((J z).right i)

def provided (ω : Ω) : Prop :=
  let lo := (J z).left i
  let p := fun j : Fin lo ↦ ω.2 j.val
  let d := serial i (overwrite s p)
  (Pack.Keyed.Policy.profile (U z k d) ω.1).serves k lo ((J z).right i) (mixedRun J hh K e f A z k i ω)

def mixedMiss : Set Ω :=
  {ω | Game.Accept k true (mixedRun J hh K e f A z k i ω) ∧
    ¬ provided J U hh K e f A z k i s ω}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem mixedMiss_eq :
    mixedMiss J U hh K e f A z k i s =
      rerun (fixedMiss J U hh K e f A z k i) ((J z).left i) s := by
  ext ω
  rfl

local notation "ν" => law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))

noncomputable def mixedRate : ℝ :=
  (ν).real (mixedMiss J U hh K e f A z k i s)

theorem stageScored_eq :
    stageScored J U hh K e S f A z k (serial i s) =
      (ν).real (attach (truncate (((J z).ord i).trans ((J z).le i)) s) ⁻¹'
        fixedMiss J U hh K e f A z k i s) := by
  unfold stageScored
  simp only [stage,serial,Equiv.apply_symm_apply]
  unfold segment
  exact Pack.Profile.scoring_eq (Pack.Keyed.Policy.profile (U z k (serial i s))) k G (f z) (A z) (S z)
    (truncate (((J z).ord i).trans ((J z).le i)) s) ((J z).ord i)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem measurable_fixedMiss : MeasurableSet (fixedMiss J U hh K e f A z k i s) :=
  Pack.Profile.measurable_projected (Pack.Keyed.Policy.profile (U z k (serial i s))) k G (f z) (A z) _ _

theorem measurable_mixedMiss : MeasurableSet (mixedMiss J U hh K e f A z k i s) := by
  rw [mixedMiss_eq]
  exact measurable_rerun _ _ _ (fun r ↦ measurable_fixedMiss J U hh K e f A z k i r)

theorem integral_mixed :
    (∫ r, stageScored J U hh K e S f A z k (serial i r) ∂block (uniform (bits z)) (q z+1)) =
      ∫ r, mixedRate J U hh K e S f A z k i r ∂block (uniform (bits z)) (q z+1) := by
  simp only [stageScored_eq,mixedRate,mixedMiss_eq]
  exact integral_attach_eq _ _ _ (fun r ↦ measurable_fixedMiss J U hh K e f A z k i r)

theorem averageScored_eq :
    averageScored J U hh K e S f A z k =
      mean (fun j ↦ ∫ r, mixedRate J U hh K e S f A z k j r
        ∂block (uniform (bits z)) (q z+1)) := by
  have eq := mean_ticket (bits z) (N z) (q z+1)
    (fun j r ↦ stageScored J U hh K e S f A z k (serial j r))
  simp only [integral_mixed] at eq
  simpa only [serial,Prod.mk.eta,Equiv.symm_apply_apply,averageScored] using eq

end Proofs.BeeKEM.Security.Live.Phase.ByKey
