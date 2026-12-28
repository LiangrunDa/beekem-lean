module

public import Proofs.BeeKEM.Security.CommonPackCostKeyedUnion
public import Proofs.BeeKEM.Security.PhaseCostByKeyFamily
public import Proofs.BeeKEM.Security.PhaseByKeyBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)

open Phase.Auto (Cuts)
open MeasureTheory SingleChallenge Batch.Path

namespace Combine

open Pack.Keyed.Meter

variable {P : Nat → Suite} {bits m q h N B R : Nat → Nat}

def raw (U : ByKey.Original P bits m q h N B) (V : ByKey.Original P bits m q h N R) :
    ByKey.Original P bits m q h N (fun z ↦ B z + R z) :=
  fun z k d ↦ Union.policy (U z k d) (V z k d)

def flex (U : ByKey.Tagged P bits m q h N B) (V : ByKey.Tagged P bits m q h N R) :
    ByKey.Tagged P bits m q h N (fun z ↦ B z + R z) :=
  fun z k d ↦ Union.join (U z k d) (V z k d)

theorem lift_raw (U : ByKey.Original P bits m q h N B) (V : ByKey.Original P bits m q h N R) :
    ByKey.lift (raw U V) = flex (ByKey.lift U) (ByKey.lift V) := rfl

section Plain

variable {U : ByKey.Original P bits m q h N B} {V : ByKey.Original P bits m q h N R}
    {A : RawGenerators U} {F : RawGenerators V}

def original (A : RawGenerators U) (F : RawGenerators V) : RawGenerators (raw U V) :=
  fun z k d ↦
    let l := A z k d
    let r := F z k d
    ⟨Union.routine l.value r.value,l.steps+r.steps+4⟩

theorem raw_fast (a : RawFast A) (b : RawFast F) : RawFast (original A F) := by
  obtain ⟨p,pp,one⟩ := a
  obtain ⟨r,pr,two⟩ := b
  refine ⟨_,(pp.add pr).add (PolyBound.const 4),?_⟩
  intro z k hk d
  obtain ⟨l,f⟩ := one z k hk d
  obtain ⟨m,g⟩ := two z k hk d
  exact ⟨Nat.add_le_add_right (Nat.add_le_add l m) 4,Union.routine_within _ _ f g⟩

end Plain

variable {U : ByKey.Tagged P bits m q h N B} {V : ByKey.Tagged P bits m q h N R}

def derived (A : FlexGenerators U) (F : FlexGenerators V) : FlexGenerators (flex U V) :=
  fun z k d ↦
    let l := A z k d
    let r := F z k d
    ⟨Union.build l.value r.value,l.steps+r.steps+4⟩

theorem flex_fast {A : FlexGenerators U} {F : FlexGenerators V} (a : FlexFast A) (b : FlexFast F) :
    FlexFast (derived A F) := by
  obtain ⟨p,pp,one⟩ := a
  obtain ⟨r,pr,two⟩ := b
  refine ⟨_,(pp.add pr).add (PolyBound.const 4),?_⟩
  intro z k hk d
  obtain ⟨l,f⟩ := one z k hk d
  obtain ⟨m,g⟩ := two z k hk d
  exact ⟨Nat.add_le_add_right (Nat.add_le_add l m) 4,Union.build_within f g⟩

structure Shared (U : ByKey.Tagged P bits m q h N B) (V : ByKey.Tagged P bits m q h N R) : Prop where
  slice : ∀ z k d a, (U z k d a).slice = (V z k d a).slice
  use : ∀ z k d a, (U z k d a).use = (V z k d a).use

variable {J : Cuts q N} {A : Derived.Actors P bits m q}
    (same : Shared U V)

include same

theorem reads (ok : Reads J V A) : Reads J (flex U V) A := by
  intro z k hk d t
  change Public.Reads (fun a c ↦ (U z k d t).use a c = true) _
  rw [same.use]
  exact ok z k hk d t

theorem keep (z k : Nat) (d : Seed (bits z) (N z) (q z+1))
    (x : Draw (P z) (m z) (q z) (h z)) (t : Transcript (User (m z))) :
    (Policy.profile (V z k d) x).Qualifies k t →
    (Policy.profile (flex U V z k d) x).Qualifies k t :=
  fun hit ↦ (Union.qualifies _ _ _ _ _ (same.slice z k d _) (same.use z k d _)).mpr (.inr hit)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}

theorem error_le (z k : Nat) :
    averageError J (flex U V) hh K e S f A z k ≤ averageError J V hh K e S f A z k := by
  apply Common.Sample.mean_le
  intro d
  refine measureReal_mono ?_
  rintro x ⟨y,score,miss⟩
  exact ⟨y,score,fun hit ↦ miss (keep same z k d x _ hit)⟩

theorem miss_le (z k : Nat) :
    averageMiss J (flex U V) hh K e S f A z k ≤ averageMiss J V hh K e S f A z k :=
  Common.Sample.mean_le fun d ↦ measureReal_mono fun w miss hit ↦ miss (keep same z k d w.1 _ hit)

theorem scored_le (z k : Nat) :
    averageScored J (flex U V) hh K e S f A z k ≤ averageScored J V hh K e S f A z k :=
  Common.Sample.mean_le fun d ↦ measureReal_mono fun w score ↦
    ⟨score.1,fun hit ↦ score.2 (keep same z k d w.1 _ hit)⟩

theorem rare_error (ok : RareError J V hh K e S f A) :
    RareError J (flex U V) hh K e S f A := by
  refine UniformSmall.mono ok fun z k _ ↦ ?_
  rw [Residual.magnitude,Residual.magnitude,
    abs_of_nonneg (averageError_nonneg J (flex U V) hh K e S f A z k),
    abs_of_nonneg (averageError_nonneg J V hh K e S f A z k)]
  exact ENNReal.ofReal_le_ofReal (error_le same z k)

theorem low (ok : Low J V hh K e S f A) :
    Low J (flex U V) hh K e S f A := by
  refine UniformSmall.mono ok fun z k _ ↦ ?_
  rw [Residual.magnitude,Residual.magnitude,
    abs_of_nonneg (averageMiss_nonneg J (flex U V) hh K e S f A z k),
    abs_of_nonneg (averageMiss_nonneg J V hh K e S f A z k)]
  exact ENNReal.ofReal_le_ofReal (miss_le same z k)

theorem rare_scored (ok : RareScored J V hh K e S f A) :
    RareScored J (flex U V) hh K e S f A := by
  refine UniformSmall.mono ok fun z k _ ↦ ?_
  rw [Residual.magnitude,Residual.magnitude,
    abs_of_nonneg (averageScored_nonneg J (flex U V) hh K e S f A z k),
    abs_of_nonneg (averageScored_nonneg J V hh K e S f A z k)]
  exact ENNReal.ofReal_le_ofReal (scored_le same z k)

end Combine

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
