module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetLog
public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoOnce

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

open Agreement.Observe.Windows

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ τ : Nat → Type}

abbrev Selectors (m q : Nat → Nat) := ∀ z, Choice (m z) (q z)

def routes (P : Nat → Suite) (bits m q : Nat → Nat) :
    Route.Plans P bits m (fun z ↦ Nat × ViewState (User (m z))) (fun z ↦ Choice (m z) (q z)) :=
  fun z ↦ plan (m z) (q z) _

theorem fast (P : Nat → Suite) (bits : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :
    Route.Fast q (routes P bits m q) := by
  have p := pq.add (PolyBound.const 1)
  refine ⟨?_,fun d ↦ ⟨_,PolyBound.const 36,fun z ↦ paid (d z)⟩⟩
  simpa only [Choice,User,Wide.Slot,Fintype.card_prod,Fintype.card_fin] using
    (pm.add (PolyBound.const 1)).mul (p.mul (p.mul p))

def RawBefore (d : Selectors m q) (A : Original P bits m σ r) :=
  ∀ z j, Before (d z) (rawPlayer q A j z)

def FlexBefore (d : Selectors m q) (T : Tagged P bits m q σ r) :=
  ∀ z j tag, Before (d z) (flexPlayer T j z tag)

variable {d : Selectors m q} {A : Original P bits m σ r} {T : Tagged P bits m q σ r}

theorem RawBefore.cut {B : Original P bits m τ r} (ok : RawBefore d A)
    (sub : RawCut A q B) : RawBefore d B :=
  fun z j y ↦ Target.cut _ (sub z j y) (ok z j y)

theorem FlexBefore.cut {B : Tagged P bits m q τ r} (ok : FlexBefore d T)
    (sub : FlexCut T B) : FlexBefore d B :=
  fun z j t y ↦ Target.cut _ (sub z j t y) (ok z j t y)

theorem RawBefore.of_valid (valid : Valid q A)
    (lock : Route.RawLocked (routes P bits m q) d q A) : RawBefore d A :=
  fun z j ↦ before _ (Actor.originals_limit q (fix A j) z) (valid z j) (lock z j)

theorem FlexBefore.of_valid (valid : TaggedValid T)
    (lock : Route.FlexLocked (routes P bits m q) d T) : FlexBefore d T :=
  fun z j tag ↦ before _ (Actor.tagged_limit (fix T j) z tag) (valid z j tag) (lock z j tag)

theorem raw_before (valid : Valid q A) (d : Selectors m q) :
    RawBefore d (Route.raw (routes P bits m q) d q A) := by
  refine RawBefore.of_valid ?_ (Route.raw_locked _ _ _ _)
  apply Route.raw_cut (tests P bits m) A _ _ valid
  intro z j y
  rw [Route.raw_player]
  exact ((routes P bits m q z).trimmed (d z) _ _).1

theorem flex_before (valid : TaggedValid T) (d : Selectors m q) :
    FlexBefore d (Route.flex (routes P bits m q) d T) := by
  refine FlexBefore.of_valid ?_ (Route.flex_locked _ _ _)
  apply Route.flex_cut (tests P bits m) T _ _ valid
  intro z j tag y
  rw [Route.flex_player]
  exact ((routes P bits m q z).trimmed (d z) _ _).1

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {j z a : Nat}

theorem RawBefore.history (ok : RawBefore d A) {t}
    (ht : t ∈ Cross.Projection.histories hh S f (fun i u _ ↦ rawPlayer q A i u) j z a) :
    At (d z) 0 t.log := by
  obtain ⟨ω,rfl⟩ := ht
  exact ((ok z j).run (protocol S hh m q z) (f z) a ω (fun _ ↦ false)).prefix
    (latest_pre a _)

theorem FlexBefore.history (ok : FlexBefore d T) {t}
    (ht : t ∈ Cross.Projection.histories hh S f (flexPlayer T) j z a) :
    At (d z) 0 t.log := by
  obtain ⟨ω,rfl⟩ := ht
  exact ((ok z j (Derived.tags ω.1)).run (protocol S hh m q z) (f z) a ω (fun _ ↦ false)).prefix
    (latest_pre a _)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
