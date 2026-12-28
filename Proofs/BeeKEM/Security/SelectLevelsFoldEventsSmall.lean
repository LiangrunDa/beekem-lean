module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsValid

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include room ok

theorem FlexPlan.small (sec : WithRegistration S (expanded m q) reveal (valid_flex pm pq S))
    (J : FlexPlan P bits m q) (safe : Clear J.C.d J.mask J.u) :
    Negligible (fun z ↦ magnitude (flexEvent hh S J.C (event J.u)) z (J.w.win z)) := by
  obtain ⟨ε,small,low⟩ := CheckedFlex.close pm pq ok sec ⟨J,safe⟩
  refine small.mono (fun z ↦ ?_)
  have le := low z 1 le_rfl
  change ENNReal.ofReal |flexEvent hh S J.C (event J.u) z (J.w.win z)| ≤ ε z
  rw [← J.total (hh := hh) (S := S) pm pq room z]
  simpa only [magnitude,J.zero pm pq S safe,sub_zero] using le

theorem RawPlan.small (sec : WithRegistration S (expanded m q) reveal (valid_raw pm pq S))
    (out : ∀ J : CheckedRaw P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (valid_root pm pq S J))
    (J : RawPlan P bits m q) (safe : Clear J.C.d J.mask J.u) :
    Negligible (fun z ↦ magnitude (rawEvent hh S J.C (event J.u)) z (J.w.win z)) := by
  obtain ⟨ε,small,low⟩ := CheckedRaw.close pm pq ok sec out ⟨J,safe⟩
  refine small.mono (fun z ↦ ?_)
  have le := low z 1 le_rfl
  change ENNReal.ofReal |rawEvent hh S J.C (event J.u) z (J.w.win z)| ≤ ε z
  rw [← J.total (hh := hh) (S := S) pm pq room z]
  simpa only [magnitude,J.zero pm pq S safe,sub_zero] using le

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
