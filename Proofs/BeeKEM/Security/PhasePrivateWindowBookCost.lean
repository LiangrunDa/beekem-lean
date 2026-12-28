module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookCode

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

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

variable (unit : Nat → Nat)

theorem raw_directory :
    RandomBits.Original.Directory (H.raw hh S A unit) (clipped q) := by
  intro b
  apply raw_stable (menu q A) (H.rawCode hh S A b) (D := H.rawBranch hh S A b)
  intro j z k _
  have lim := Actor.originals_limit q (fix (A (clipped q z k)) j)
  simp only [rawBranch,rawTests,clipped,Cap.idempotent]
  exact Cap.raw_byKey_eq (cuts q) _ hh S.e S.fill S.pad _
    (H.stable P bits h j) lim b z k

theorem flex_directory :
    RandomBits.Tagged.Directory (H.flex hh S T unit) (clipped q) := by
  intro b
  apply flex_stable (menu q T) (H.flexCode hh S T b) (D := H.flexBranch hh S T b)
  intro j z k _
  have lim := Actor.tagged_limit (fix (T (clipped q z k)) j)
  simp only [flexBranch,flexTests,clipped,Cap.idempotent]
  exact Cap.flex_byKey_eq (cuts q) _ hh S.e S.enc S.fill S.pad _
    (fun z k ↦ by funext x tag; exact congrFun (H.stable P bits h j z k) x) lim b z k

variable (b : Bool) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pL : PolyBound L) (fast : H.Fast)
include ok pm pq ph pL fast

theorem raw_inner (active : RawReady q A) :
    ∃ v, PolyBound v ∧ ∀ j, Compile.Original.Bounded (H.rawCode hh S A b j) v := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  obtain ⟨v,pv,table⟩ := H.ready P bits h pm pq fast
  obtain ⟨p,pp,stages⟩ := Grouped.Meter.whole_timely q
  refine ⟨_,ByKey.Meter.total_poly b ok.bits pm pq ph (PolyBound.const 1).clog_two
    pL pp pu pv,?_⟩
  intro j z k hk
  exact ByKey.Meter.raw_bounded (schedule q) _ hh S.e S.fill S.pad
    (fix (A (clipped q z k)) j) b stages (table j) (fee _ j) z k hk

theorem flex_inner (active : FlexReady T) :
    ∃ v, PolyBound v ∧ ∀ j, Flex.Machine.Bounded (H.flexCode hh S T b j) v := by
  obtain ⟨u,pu,fee⟩ := active.fixed
  obtain ⟨v,pv,table⟩ := H.derived_ready P bits h pm pq fast
  obtain ⟨p,pp,stages⟩ := Grouped.Meter.whole_timely q
  refine ⟨_,ByKey.Meter.total_poly b ok.bits pm pq ph (PolyBound.const 1).clog_two
    pL pp pu pv,?_⟩
  intro j z k hk
  exact ByKey.Meter.flex_bounded (schedule q) _ hh S.e S.enc S.fill S.pad
    (fix (T (clipped q z k)) j) b stages (table j) (fee _ j) z k hk

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
