module

public import Proofs.BeeKEM.Security.PhasePrivateWindowCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (i d : Nat)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

open Oracle.RandomBits (clipped)

variable (unit : Nat → Nat)

theorem raw_directory :
    RandomBits.Original.Directory (raw hh S room A unit) (clipped q) := by
  rintro ⟨a,d,b⟩
  apply raw_stable (menu q A) (rawCode hh S room a d A b) (D := rawBranch hh S a d A b)
  intro j z k _
  have lim := Actor.originals_limit q (fix (A (clipped q z k)) j)
  have same := Training.stable (P := P) (h := h) (Training.plans m q a d)
    (Ordinary.table S hh (fun _ ↦ Data.unchanged) (fun u _ ↦ rawPlayer q (A (clipped q z k)) j u))
    (S.T.positive m q h) (steps m q a d)
  simp only [rawBranch,rawTests,clipped,Cap.idempotent]
  unfold Private.Ideal.rawTests Randomize.raw
  apply congrArg Phase.collect
  funext t
  exact Cap.raw_audit_eq (Filtered.Direct.cuts q) _ _ hh S.e S.fill S.pad _
    (fun _ _ ↦ rfl) (same t.val) lim b z k

theorem flex_directory :
    RandomBits.Tagged.Directory (flex hh S room T unit) (clipped q) := by
  rintro ⟨a,d,b⟩
  apply flex_stable (menu q T) (flexCode hh S room a d T b) (D := flexBranch hh S a d T b)
  intro j z k _
  have lim := Actor.tagged_limit (fix (T (clipped q z k)) j)
  have same := Training.stable (P := P) (h := h) (Training.plans m q a d)
    (Ordinary.table S hh (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j))
    (S.T.positive m q h) (steps m q a d)
  simp only [flexBranch,flexTests,clipped,Cap.idempotent]
  unfold Private.Ideal.flexTests Randomize.flex
  apply congrArg Phase.collect
  funext t
  exact Cap.flex_audit_eq (Filtered.Direct.cuts q) _ _ hh S.e S.enc S.fill S.pad _
    (fun _ _ ↦ rfl) (fun z k ↦ by funext x tag; exact congrFun (same t.val z k) x) lim b z k

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
