module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferGate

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

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

open Many (someSlot)
open Many.Isolated (FlexYes RawYes)
variable {u : Many.Test m q} {S : Setup P bits} {hh : ∀ z, 0 < h z}
    (pm : PolyBound m) (pq : PolyBound q)

def Includes (D : Library m q) (u : Many.Test m q) :=
  ∀ ⦃z k⦄, k ≤ q z+2 → ∀ ⦃t : Transcript (User (m z))⦄, Timing.Actual t.dag t.log →
    missed D z k t → someSlot u z k t

theorem flex_yes (C : Includes D u) (s : Schedule q) (T : Tagged P bits m q σ r) :
    FlexYes hh S s u (FinalTests.tagged (gate D pm pq) s.win T) := by
  intro z j bit ω
  simp only [FinalTests.flex_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pm pq s G (Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ flexPlayer T j.val z (Derived.tags x)) bit ω
  intro yes
  apply C (s.cap z) _ (pass yes)
  exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ (Derived.transform (S.enc z) (S.decode z))

theorem raw_yes (C : Includes D u) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :
    RawYes hh S s u (FinalTests.original (gate D pm pq) s.win A) := by
  intro z j bit ω
  simp only [FinalTests.raw_player]
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  have pass := endpoint D pm pq s G Data.unchanged
    (fun _ ↦ rawPlayer q A j.val z) bit ω
  intro yes
  apply C (s.cap z) _ (pass yes)
  exact Timing.actual_derived G _ ω (fun _ ↦ bit) _ Data.unchanged

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
