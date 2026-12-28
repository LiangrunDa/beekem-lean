module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsFixed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)
include room ok pr

theorem flex_windows (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    {T : Tagged P bits m q σ r} (fast : FlexFast T) :
    ∃ (C : FlexCase P bits m q) (s : Schedule q), ∀ D : Library m q,
      ∃ ε : Nat → ℝ≥0∞, Negligible ε ∧
        ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ (Target.factor m q z : ℝ≥0∞) *
          (ε z + magnitude (flexEvent hh S (flex_case pm pq D s C) (vote m)) z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨s,top⟩ := Reads.peak q (flexKI S hh T)
  obtain ⟨y,τ,B,fee,before,le⟩ := Target.flex_reduce S hh s.win ok.bits pm pq pr fast
  let C : FlexCase P bits m q := ⟨τ,y,B,fee,before⟩
  refine ⟨C,s,fun D ↦ ?_⟩
  obtain ⟨ε,small,low⟩ := flex_close (hh := hh) pm pq room ok D C sec
  refine ⟨ε,small,fun z k hk ↦ ?_⟩
  have cap : flexKI S hh T z k = flexKI S hh T z (clipped q z k) := by
    rw [Phase.Private.flex_eq S hh T,magnitude,magnitude,Disclosure.flex_capped (q := q) hh S T z k]
  rw [cap,flex_rate pm pq D s C z]
  refine (top z k hk).trans ((le z).trans (mul_le_mul_right ?_ _))
  have cut : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  have base := low z (s.win z) (s.pos z)
  simp only [magnitude,cut] at base
  rw [Phase.Private.flex_eq]
  refine le_trans ?_ (add_le_add_left base _)
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le
    (totalFlex hh S C.player z (s.win z) - flexEvent hh S C (missed D C.d) z (s.win z))
    (flexEvent hh S C (missed D C.d) z (s.win z))

theorem raw_windows (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    {A : Phase.Private.Original P bits m σ r} (fast : RawFast q A) :
    ∃ (C : RawCase P bits m q) (s : Schedule q), ∀ D : Library m q,
      ∃ ε : Nat → ℝ≥0∞, Negligible ε ∧
        ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ (Target.factor m q z : ℝ≥0∞) *
          (ε z + magnitude (rawEvent hh S (raw_case pm pq D s C) (vote m)) z (s.win z)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨s,top⟩ := Reads.peak q (rawKI S hh A q)
  obtain ⟨y,τ,B,fee,before,le⟩ := Target.raw_reduce S hh s.win ok.bits pm pq pr fast
  let C : RawCase P bits m q := ⟨τ,y,B,fee,before⟩
  refine ⟨C,s,fun D ↦ ?_⟩
  obtain ⟨ε,small,low⟩ := raw_close (hh := hh) pm pq room ok D C sec out
  refine ⟨ε,small,fun z k hk ↦ ?_⟩
  have cap : rawKI S hh A q z k = rawKI S hh A q z (clipped q z k) := by
    rw [Phase.Private.raw_eq S hh A,magnitude,magnitude,Disclosure.raw_capped (q := q) hh S A z k]
  rw [cap,raw_rate pm pq D s C z]
  refine (top z k hk).trans ((le z).trans (mul_le_mul_right ?_ _))
  have cut : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  have base := low z (s.win z) (s.pos z)
  simp only [magnitude,cut] at base
  rw [Phase.Private.raw_eq]
  refine le_trans ?_ (add_le_add_left base _)
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le
    (totalRaw m q h hh S C.player z (s.win z) - rawEvent hh S C (missed D C.d) z (s.win z))
    (rawEvent hh S C (missed D C.d) z (s.win z))

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
