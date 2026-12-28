module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmStopMass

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

theorem on_path (x : Draw P (m+1) Q h) (ok : Wide.Valid K x) :
    chosen D k plan x =
      result test width r (reports hh k 0 (Common.Route.Adaptive.tape x)) 0 p :=
  (picked_eq hh k plan K e x ok).symm

theorem active (x : Draw P (m+1) Q h) (ok : Wide.Valid K x) :
    (0 < k ∧ k ≤ (chosen D k plan x).last.late) ↔
      0 < k ∧ (k ≤ r ∨ k = r+1 ∧ silence test hh p x) := by
  rw [on_path test width r p hh K e k x ok, value]
  exact and_congr_right fun pos ↦ or_congr Iff.rfl (and_congr_right fun _ ↦ silent _ _ _ _ pos)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

    (S : Sources P Unit)

noncomputable def curve : ℝ :=
  if 0 < k ∧ k ≤ r then 1/2
  else if k = r+1 then S.pairs.real (miss test)^p * (1/2) else 0

variable (v : Two.Consistent S K)

include v

theorem weighted :
    (draws S (m+1) Q h).real {x | 0 < k ∧ k ≤ (chosen D k plan x).last.late} * (1/2) =
      curve test r p k S := by
  let E := {x : Draw P (m+1) Q h | 0 < k ∧ (k ≤ r ∨ k = r+1 ∧ silence test hh p x)}
  have eq : (draws S (m+1) Q h).real {x | 0 < k ∧ k ≤ (chosen D k plan x).last.late} =
      (draws S (m+1) Q h).real E :=
    measureReal_congr ((Wide.valid S _ _ _ v).mono fun x ok ↦
      active test width r p hh K e k x ok)
  rw [eq, curve]
  split
  · rename_i small
    have all : E = Set.univ := Set.eq_univ_of_forall fun x ↦ ⟨small.1, .inl small.2⟩
    simp [all]
  · rename_i large
    split
    · rename_i edge
      have tail : E = {x | silence test hh p x} := by
        ext x
        simp only [E, Set.mem_ofPred_eq, edge, Nat.succ_pos, Nat.not_succ_le_self,
          true_and, false_or]
      have le : p ≤ Q + 1 := by unfold budget Broadcast.capacity; omega
      rw [tail, probability test hh S (m+1) le]
    · rename_i far
      have empty : E = ∅ := by
        ext x
        exact iff_false_intro fun ⟨pos,yes⟩ ↦ yes.elim (fun lo ↦ large ⟨pos,lo⟩)
          (fun hi ↦ far hi.1)
      rw [empty, measureReal_empty, zero_mul]

variable (speed : ∀ sk, (test sk).steps ≤ u)
include speed

theorem exact_rate (f : Transform (Draw P (m+1) Q h) (n+1)) :
    (Data.derived D f).game.outputProb (law (draws S (m+1) Q h) (uniform (n+1)))
      A k true (fun _ ↦ false) = curve test r p k S :=
  (rate D f k plan (valid test width r p speed).fits _).trans (weighted test width r p hh K e k S v)

theorem raw_rate :
    Plain.rate (q := Q) hh K e S A k false = curve test r p k S := by
  rw [Plain.rate, ← Data.original]
  exact exact_rate test width r p hh K e k S v speed Data.unchanged

theorem flex_rate (enc : P.DK → Bits (n+1)) (decode : Bits (n+1) → P.SK) :
    Derived.rate (q := Q) hh K e enc decode S (fun _ ↦ A) k false = curve test r p k S :=
  exact_rate test width r p hh K e k S v speed (Derived.transform enc decode)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
