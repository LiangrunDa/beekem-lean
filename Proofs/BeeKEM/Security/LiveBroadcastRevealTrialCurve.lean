module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealTrialBranches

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

theorem eligible (f : Transform (Draw P (m+1) (budget m p r) h) (n+1)) (x : Draw P (m+1) Q h) :
    (0 < k ∧ k ≤ (chosen D f x k B).last.late) ↔
      0 < k ∧ (k ≤ r ∨ k = r+1 ∧ chosen D f x k B = Warm.Stop.full m p r) := by
  rw [chosen, active, all_fallback]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] (S : Sources P Unit)
    (v : Two.Consistent S K) (g : MapKey P (n+1))
    (f : Transform (Draw P (m+1) (budget m p r) h) (n+1)) (align : Wide.Select.Matches g e f)

local notation "α" => Measure.real (oneLaw S) (failed test g)

open SingleChallenge

noncomputable def curve : ℝ :=
  if 0 < k ∧ k ≤ r then 1/2
  else if k = r+1 then α^p * (1/2) else 0

include deep v

include align in
theorem exact_rate :
    (Data.derived D f).game.outputProb (law (draws S (m+1) Q h) (uniform (n+1)))
      (B).player k true (fun _ ↦ false) = curve test r p k S g := by
  rw [rate D f k B (fits test width r p) rfl, curve]
  split
  · rename_i low
    have all : {x | 0 < k ∧ k ≤ (chosen D f x k B).last.late} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (eligible test width r p hh K e k f x).mpr
        ⟨low.1,.inl low.2⟩
    simp [all]
  · rename_i inactive
    split
    · rename_i edge
      have eq : {x | 0 < k ∧ k ≤ (chosen D f x k B).last.late} =
          {x | chosen D f x k B = Warm.Stop.full m p r} := by
        ext x
        have pos : 0 < k := by omega
        have small : ¬ k ≤ r := by omega
        simp only [Set.mem_ofPred_eq]
        rw [eligible, and_iff_right pos, or_iff_right small, and_iff_right edge]
      rw [eq,fallback test width r p hh deep K e k S v g f align (by omega)]
    · rename_i high
      have empty : {x | 0 < k ∧ k ≤ (chosen D f x k B).last.late} = ∅ := by
        ext x
        refine iff_false_intro (fun ok ↦ ?_)
        obtain ⟨pos,safe⟩ := (eligible test width r p hh K e k f x).mp ok
        exact safe.elim (fun le ↦ inactive ⟨pos,le⟩) (fun h ↦ high h.1)
      rw [empty,measureReal_empty,zero_mul]

theorem raw_rate :
    Plain.rate (q := Q) hh K e S (B).player k false = curve test r p k S (Wide.Select.plain e) := by
  rw [Plain.rate, ← Data.original]
  exact exact_rate test width r p hh deep K e k S v _ _ (plain_matches e)

theorem flex_rate (enc : P.DK → Bits (n+1)) {decode : Bits (n+1) → P.SK}
    (parse : Function.LeftInverse decode e) :
    Derived.rate (q := Q) hh K e enc decode S (fun _ ↦ (B).player) k false =
      curve test r p k S (Wide.Select.derived enc) :=
  exact_rate test width r p hh deep K e k S v _ _ (derived_matches enc parse)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads.Trial
