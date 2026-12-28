module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealTrialSignal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Common.Route (Initial)
open Proofs.BeeKEM.Security.Batch (Pair)
open Warm (Outcome End)
variable {m n p r q h k : Nat}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
variable (test : Test P n) (width : Fin (m+1)) (r p : Nat)
    (hh : 0 < h) (deep : 1 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1)) (k : Nat)

local notation "Q" => budget m p r
local notation "D" => generate (m+1) (budget m p r) h hh K e
local notation "B" => policy test width r p

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] (S : Sources P Unit)
    (v : Two.Consistent S K) (g : MapKey P (n+1))
    (f : Transform (Draw P (m+1) (budget m p r) h) (n+1)) (align : Wide.Select.Matches g e f)

local notation "α" => Measure.real (oneLaw S) (failed test g)

include deep v align

theorem fallback (pos : 0 < k) :
    (draws S (m+1) Q h).real {x | chosen D f x k B = Warm.Stop.full m p r} = α ^ p := by
  refine Eq.trans ?_ (mass S deep (m+1) (enough (m := m) r p) (failed test g))
  refine measureReal_congr ((Wide.valid S _ _ _ v).mono fun x ok ↦ ?_)
  exact (all_fallback test width r p _ _).trans
    (quiet_eq hh deep K e g f align x ok 0 test pos p)

theorem first_stop (pos : 0 < k) {i : Nat} (lt : i < p) :
    (draws S (m+1) Q h).real {x | chosen D f x k B = Warm.Stop.quick width i r} =
      α ^ i * (1-α) := by
  let E := fun d ↦ {x : Draw P (m+1) Q h |
    ∀ j < d, row deep x (Repeated.slot Q (j+1)) ∈ failed test g}
  have sub : E (i+1) ⊆ E i := fun _ yes _ lo ↦ yes _ (Nat.le.step lo)
  have lim : i+1 ≤ Q+1 := lt.trans_le (enough (m := m) r p)
  have eq : (draws S (m+1) Q h).real {x | chosen D f x k B = Warm.Stop.quick width i r} =
      (draws S (m+1) Q h).real (E i \ E (i+1)) := by
    refine measureReal_congr ((Wide.valid S _ _ _ v).mono fun x ok ↦ ?_)
    have head := quiet_eq hh deep K e g f align x ok 0 test pos
    exact (quick_iff test width r p _ _ lt).trans
      (and_congr (head i) (not_congr (head (i+1))))
  have meas : MeasurableSet (E (i+1)) := by
    simp only [E, Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    have eval := (measurable_pi_apply (Repeated.slot Q (j+1))).comp
      (read_law S deep (m+1) Q).measurable
    exact (Set.to_countable _).measurableSet.preimage eval
  rw [eq, measureReal_sdiff sub meas]
  dsimp only [E]
  rw [mass S deep _ (show i ≤ Q+1 by omega),mass S deep _ lim, pow_succ,mul_sub,mul_one]

open SingleChallenge

theorem fallback_group (requested : All.People m → Bool) (captain : requested 0 = true)
    (pos : 0 < k) (le : k ≤ r+1) :
    (law (draws S (m+1) Q h) (uniform (n+1))).real
      {ω | chosen D f ω.1 k B = Warm.Stop.full m p r ∧
        GroupEvent 0 (All.second m) (Warm.Stop.group (Fin.last m) (r+1)).others p k requested
          ((Data.derived D f).game.run (B).player k (fun _ ↦ false) ω)} =
      α^p * (1/2)^(m+2) := by
  refine (joint D f k B (fits test width r p) (draws S (m+1) Q h)
    (Warm.Stop.full m p r) requested pos le).trans ?_
  rw [fallback test width r p hh deep K e k S v g f align pos]
  rw [show (Warm.Stop.full m p r).last.others.length = m from Warm.Stop.size (Fin.last m) (r+1)]
  exact ite_eq_left captain

theorem short_group (requested : All.People m → Bool) (captain : requested 0 = true)
    (pos : 0 < k) (le : k ≤ r) {i : Nat} (lt : i < p) :
    (law (draws S (m+1) Q h) (uniform (n+1))).real
      {ω | chosen D f ω.1 k B = Warm.Stop.quick width i r ∧
        GroupEvent 0 (All.second m) (Warm.Stop.group width r).others i k requested
          ((Data.derived D f).game.run (B).player k (fun _ ↦ false) ω)} =
      α^i * (1-α) * (1/2)^(width.val+2) := by
  refine (joint D f k B (fits test width r p) (draws S (m+1) Q h)
    (Warm.Stop.quick width i r) requested pos le).trans ?_
  rw [first_stop test width r p hh deep K e k S v g f align pos lt]
  rw [show (Warm.Stop.quick width i r).last.others.length = width.val from Warm.Stop.size width r]
  exact ite_eq_left captain

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial
