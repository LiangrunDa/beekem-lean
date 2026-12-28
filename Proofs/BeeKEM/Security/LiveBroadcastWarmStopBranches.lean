module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n p q r h u k : Nat}

open MeasureTheory SingleChallenge Proofs.BeeKEM.Security.Batch.Path
variable (test : Test P) (width : Fin (m+1)) (r p : Nat)
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1))
    (k : Nat)
local notation "Q" => budget m p r
local notation "D" => generate (m+1) (budget m p r) h hh K e
local notation "plan" => Opening.plan (Program.opening (program test width r p))
local notation "A" => Opening.act (Program.opening (program test width r p)) n

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

    (S : Sources P Unit) (v : Two.Consistent S K)

theorem count : p ≤ budget m p r + 1 := by unfold budget Broadcast.capacity; omega

include v in
theorem final_mass (pos : 0 < k) :
    (draws S (m+1) Q h).real {x | chosen D k plan x = full m p r} = S.pairs.real (miss test)^p :=
  (measureReal_congr ((Wide.valid S (m+1) Q h v).mono fun x ok ↦
    final_path test width r p hh K e k x ok pos)).trans
    (probability test hh S (m+1) (count (m := m) r p))

variable [Countable P.SK] [MeasurableSingletonClass P.SK]

theorem measurable (m q p : Nat) :
    MeasurableSet {x : Draw P m q h | silence test hh p x} := by
  simp only [silence, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  apply MeasurableSet.iInter
  intro _
  have read : Measurable fun x : Draw P m q h ↦ (x.1 (cell hh i)).2 :=
    measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)
  exact (Set.to_countable {sk | (test sk).value = false}).measurableSet.preimage read

include v in
theorem quick_mass (pos : 0 < k) {i : Nat} (lt : i < p) :
    (draws S (m+1) Q h).real {x | chosen D k plan x = quick width i r} =
      S.pairs.real (miss test)^i * (1 - S.pairs.real (miss test)) := by
  let E := fun j ↦ {x : Draw P (m+1) Q h | silence test hh j x}
  have sub : E (i+1) ⊆ E i := fun _ ok _ lo hi ↦ ok _ lo (Nat.le.step hi)
  have lim : i+1 ≤ Q+1 := lt.trans_le (count (m := m) r p)
  have eq : (draws S (m+1) Q h).real {x | chosen D k plan x = quick width i r} =
      (draws S (m+1) Q h).real (E i \ E (i+1)) :=
    measureReal_congr ((Wide.valid S (m+1) Q h v).mono fun x ok ↦
      quick_path test width r p hh K e k lt x ok pos)
  rw [eq, measureReal_sdiff sub (measurable test hh _ _ _),
    probability test hh S (m+1) (show i ≤ Q+1 by omega),
    probability test hh S (m+1) lim, pow_succ, mul_sub, mul_one]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
