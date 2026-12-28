module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookEvent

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
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)
    (X : Nat → Derived.Actors P bits m q)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Residual (Amount magnitude)
open Lottery.Retry (mean mean_const)
open scoped ENNReal

def Pass (j z a : Nat) (x : Transcript (User (m z))) : Prop :=
  registered (H.field j z a) a (H.rows j z a) x

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

local notation "μ₀" => fun z ↦ law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))

noncomputable def lost (j : Nat) : Amount :=
  Cap.amount q fun z a ↦
    diff fun b ↦ (μ₀ z).real {ω |
      let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
      Game.Accept a true t ∧ ¬ H.Pass j z a t}

noncomputable def residual : Amount :=
  Randomize.avg (count r) (H.lost hh S f Y)

noncomputable def lack (j : Nat) : Amount :=
  Cap.amount q fun z a ↦ (μ₀ z).real
    {ω | ¬ H.Pass j z a (Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω false)}

variable (lim : ∀ a j z u, Game.QueryBound (Y a j z u) (q z+1))

include lim

theorem balance_eq (j z k : Nat) :
    Joint.averageBalance (cuts q) (ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S f (Y (clipped q z k) j) z k = H.lost hh S f Y j z k := by
  let a := clipped q z k
  refine (congrArg mean (funext fun u ↦ ?_)).trans
    (mean_const ((cuts q z).nonempty (bits z)) (H.lost hh S f Y j z k))
  unfold Joint.stageBalance Joint.balance lost Cap.amount
  apply congrArg diff
  funext b
  exact congrArg (μ₀ z).real
    (event k (protocol S hh m q z) (f z) _ (lim a j z) (cuts q z) u
      (H.positive z) (H.field j z a) (H.rows j z a) b)

theorem missed_eq : H.missed hh S f r Y = Randomize.avg (count r) (H.lack hh S f Y) := by
  funext z k
  let a := clipped q z k
  apply congrArg mean
  funext j
  refine (congrArg mean (funext fun u ↦ ?_)).trans
    (mean_const ((cuts q z).nonempty (bits z)) (H.lack hh S f Y j.val z k))
  apply congrArg (μ₀ z).real
  ext ω
  exact not_congr (stage_iff k (protocol S hh m q z) (f z) _ (lim a j.val z) (cuts q z) u
    (H.positive z) (H.field j.val z a) (H.rows j.val z a) ω false)

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
