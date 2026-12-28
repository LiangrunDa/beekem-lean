module

public import Proofs.BeeKEM.Security.VisibleRouteTraffic
public import Proofs.BeeKEM.Security.FrontierTargets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace Wallet

open FrontierBound
open Pinned (Schedule)
open Agreement

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {d : Nat}
    {u : Many.Test m q}

def filtered (u : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ u z k i t ∧ TracePlan.Visible t

def hard (m q : Nat → Nat) (d : Nat) : Many.Test m q :=
  fun z k i t ↦ filtered (remaining m q d) z k i t ∧ ¬ light d i t

theorem hard_of (d₀ : 3 ≤ d) :
    Transfer.Output.Sub (filtered (CountTests.residual m q (FrontierBound.budget q d))) (hard m q d) := by
  obtain ⟨N,sub⟩ := remaining_of (m := m) (q := q) d₀
  refine ⟨N,?_⟩
  rintro z k ge pos cap i t run hit ⟨part,vis⟩
  have rest := sub ge pos cap run hit ⟨part,vis.not_unseen i⟩
  exact ⟨⟨rest,vis⟩,fun ok ↦ ok.safe run hit vis d₀ rest.2⟩

theorem hard_never (d : Nat) (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    Transfer.Output.Sub (hard m q d) (Transfer.Output.never m q) := by
  obtain ⟨N,sub⟩ := remaining_never (m := m) d few
  exact ⟨N,fun {_ _} ge pos cap {_ _} run hit yes ↦ sub ge pos cap run hit yes.1.1⟩

theorem accepted {M : Nat} (F : EndFilter.Test (User M)) (t : Transcript (User M)) :
    TracePlan.Visible (EndFilter.accept F (VisibleRoute.project t)) :=
  VisibleRoute.visible t

def flexCase (pq : PolyBound q) (C : FlexCase P bits m q) : FlexCase P bits m q :=
  ⟨_,C.d,VisibleRoute.flex C.player,VisibleRoute.flex_fast pq C.fast,
    VisibleRoute.flex_before C.before⟩

def rawCase (pq : PolyBound q) (C : RawCase P bits m q) : RawCase P bits m q :=
  ⟨_,C.d,VisibleRoute.raw C.player,VisibleRoute.raw_fast pq C.fast,
    VisibleRoute.raw_before C.before⟩

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_filtered {C : FlexCase P bits m q} {w : Schedule q} {F : Spot.Test m q}
    (yes : Many.Isolated.FlexYes hh S w u (FinalTests.tagged F w.win (VisibleRoute.flex C.player))) :
    Many.Isolated.FlexYes hh S w (filtered u) (FinalTests.tagged F w.win (VisibleRoute.flex C.player)) := by
  intro z j bit ω t ht
  obtain ⟨i,hit,part⟩ := yes z j bit ω ht
  refine ⟨i,hit,part,?_⟩
  dsimp only [t]
  simp only [FinalTests.flex_player,VisibleRoute.flex_player,EndFilter.run_filter,
    VisibleRoute.endpoint]
  exact accepted _ _

theorem raw_filtered {C : RawCase P bits m q} {w : Schedule q} {F : Spot.Test m q}
    (yes : Many.Isolated.RawYes hh S w u (FinalTests.original F w.win (VisibleRoute.raw C.player))) :
    Many.Isolated.RawYes hh S w (filtered u) (FinalTests.original F w.win (VisibleRoute.raw C.player)) := by
  intro z j bit ω t ht
  obtain ⟨i,hit,part⟩ := yes z j bit ω ht
  refine ⟨i,hit,part,?_⟩
  dsimp only [t]
  simp only [FinalTests.raw_player,VisibleRoute.raw_player,EndFilter.run_filter,
    VisibleRoute.endpoint]
  exact accepted _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {D : Transfer.Condition m q} (pm : PolyBound m) (pq : PolyBound q)

include pm pq

theorem flex_reduce (pb : PolyBound bits)
    (pass : Transfer.FlexPass hh S D) (inc : Transfer.Includes D u)
    (test : Transfer.FlexTarget hh S (filtered u)) (C : FlexCase P bits m q) :
    UniformSmall (flexKI S hh (VisibleRoute.flex C.player)) := by
  have close := Transfer.flex_transfer pm pq (PolyBound.const 0) pb D pass
    (VisibleRoute.flex_fast pq C.fast)
  obtain ⟨w,ε,negl,yes,le⟩ := Transfer.flex_windows pq inc close
  refine ⟨_,negl.add (test (Pinned.selectFlex pq w (Transfer.gate D pq) (flexCase pq C)) w ?_),le⟩
  exact flex_filtered (C := C) yes

theorem raw_reduce (pb : PolyBound bits)
    (pass : Transfer.RawPass hh S D) (inc : Transfer.Includes D u)
    (test : Transfer.RawTarget hh S (filtered u)) (C : RawCase P bits m q) :
    UniformSmall (rawKI S hh (VisibleRoute.raw C.player) q) := by
  have close := Transfer.raw_transfer pm pq (PolyBound.const 0) pb D pass
    (VisibleRoute.raw_fast pq C.fast)
  obtain ⟨w,ε,negl,yes,le⟩ := Transfer.raw_windows pq inc close
  refine ⟨_,negl.add (test (Pinned.selectRaw pq w (Transfer.gate D pq) (rawCase pq C)) w ?_),le⟩
  exact raw_filtered (C := C) yes

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
