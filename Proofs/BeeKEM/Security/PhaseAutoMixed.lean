module

public import Proofs.BeeKEM.Security.PhaseAutoProject
public import Proofs.BeeKEM.Security.PhaseAutoIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common.Route.Adaptive
open Wide.Select.Lottery.Retry (mean)

def serial {n N Q : Nat} (i : Fin N) (r : Fin Q → Bits n) : Seed n N Q :=
  (ticket n N Q).symm (i,r)

variable {X : Nat → Type} {P : Nat → Suite} {bits m q h N L : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (J : Cuts q N) (U : Tagged P X bits m q N L)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (z k : Nat) (i : Fin (N z)) (s : Fin (q z+1) → Bits (bits z))

local notation "G" => generate (m z) (q z) (h z) (hh z) (K z) (e z)
local notation "Ω" => Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))

def fixedMiss : Set Ω :=
  let d := serial i s
  projected (U.menu z k d) (U.initial z k d) (U.look z k d) G (f z) (A z) k
    ((J z).right i) (truncate (((J z).ord i).trans ((J z).le i)) s)

def mixedRun (ω : Ω) : Transcript (User (m z)) :=
  (Data.derived G (f z)).game.run (A z (Derived.tags ω.1)) k (switch ((J z).right i)) ω

def provided (ω : Ω) : Prop :=
  let lo := (J z).left i
  let p := fun j : Fin lo ↦ ω.2 j.val
  let d := serial i (overwrite s p)
  served (U.menu z k d) (U.initial z k d) (U.look z k d) G (f z) (A z) k
    ((J z).right i) p ω.1 (mixedRun J hh K e f A z k i ω)

def mixedMiss : Set Ω :=
  {ω | Game.Accept k true (mixedRun J hh K e f A z k i ω) ∧
    ¬ provided J U hh K e f A z k i s ω}

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem mixedMiss_eq :
    mixedMiss J U hh K e f A z k i s =
      rerun (fixedMiss J U hh K e f A z k i) ((J z).left i) s := by
  ext ω
  simp only [mixedMiss,rerun,fixedMiss,projected,uncovered,provided,seedWithPrefix,
    truncate_overwrite,Set.mem_ofPred_eq,mixedRun]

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
  apply congrArg (Measure.real ν)
  exact scoring_eq (U.menu z k (serial i s))
    (U.initial z k (serial i s)) (U.look z k (serial i s)) G (f z) (A z) k _
    (truncate (((J z).ord i).trans ((J z).le i)) s) ((J z).ord i)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem measurable_fixedMiss : MeasurableSet (fixedMiss J U hh K e f A z k i s) :=
  measurable_projected _ _ _ _ _ _ _ _ _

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

end Proofs.BeeKEM.Security.Live.Phase.Auto
