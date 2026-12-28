module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopBranches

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
    (f : Transform (Draw P (m+1) (budget m p r) h) (n+1))
    (speed : ∀ sk, (test sk).steps ≤ u) (pos : 0 < k) (requested : All.People m → Bool)
    (captain : requested 0 = true)

include v speed pos captain f

theorem final_group (le : k ≤ r+1) :
    (law (draws S (m+1) Q h) (uniform (n+1))).real
      {ω | groupWith D f plan id k requested (full m p r) ω} =
      S.pairs.real (miss test)^p * (1/2)^(m+2) := by
  rw [joint D f plan id k requested (valid test width r p speed).fits (draws S (m+1) Q h)
    (full m p r) pos le, final_mass test width r p hh K e k S v pos]
  rw [show (full m p r).last.others.length = m from size (Fin.last m) (r+1)]
  exact ite_eq_left captain

variable [Countable P.SK] [MeasurableSingletonClass P.SK]

theorem quick_group (le : k ≤ r) {i : Nat} (lt : i < p) :
    (law (draws S (m+1) Q h) (uniform (n+1))).real
      {ω | groupWith D f plan id k requested (quick width i r) ω} =
      S.pairs.real (miss test)^i * (1 - S.pairs.real (miss test)) *
        (1/2)^(width.val+2) := by
  rw [joint D f plan id k requested (valid test width r p speed).fits (draws S (m+1) Q h)
    (quick width i r) pos le, quick_mass test width r p hh K e k S v pos lt]
  rw [show (quick width i r).last.others.length = width.val from size width r]
  exact ite_eq_left captain

theorem both (le : k ≤ r) {i : Nat} (lt : i < p)
    (mass : 0 < S.pairs.real (miss test)) (small : S.pairs.real (miss test) < 1) :
    let μ := law (draws S (m+1) Q h) (uniform (n+1))
    0 < μ.real {ω | groupWith D f plan id k requested (quick width i r) ω} ∧
    0 < μ.real {ω | groupWith D f plan id k requested (full m p r) ω} := by
  dsimp only
  rw [quick_group test width r p hh K e k S v f speed pos requested captain le lt,
    final_group test width r p hh K e k S v f speed pos requested captain (Nat.le.step le)]
  have := sub_pos.mpr small
  constructor <;> positivity

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
