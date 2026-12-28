module

public import Proofs.BeeKEM.PPT.Frontier.PilotTarget

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Pilot

section

variable {P : Suite} {m n q h : Nat} {I : Type}
    (f : Intake.Selector P m q I)
    (hh : 0 < h) (k : Nat) (i : Wide.Slot q) (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)
    {L : Nat} (G : I → Adaptive.Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n)

open Intake (axis)
open Adaptive (Listing)

theorem difference (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (sound : ∀ d, (G d).Sound k i)
    (C : Draw P m q h → Transcript (User m) → Prop)
    (ok : ∀ x t, Function.Injective (Wide.table x) → Levels.Replay.RealLog q hh k t → Screen.Accept k i.val t →
      (C x t ↔ (G (f (Derived.tags x) (Intake.initial x))).covered hh k i t)) :
    ENNReal.ofReal |diff (Adaptive.axisRate hh K e F k A i S
      (fun x t ↦ Screen.Accept k i.val t ∧ C x t)) -
      diff (axis f hh k i A S G K e F)| ≤
      Levels.Registration.active n (Groups.repeats S m q h) +
      Levels.Registration.active n (Groups.repeats S m q h) := by
  unfold axis
  apply Listing.rate_error
  intro b w inj
  let d := f (Derived.tags w.1) (Intake.initial w.1)
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) F k
    (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have same : Groups.outcome hh K e F k A i b w = Groups.transcript hh K e F k A w.1 y := view
  rw [same]
  have real : Levels.Replay.RealLog q hh k (Groups.transcript hh K e F k A w.1 y) :=
    .mk K e F w.1 y (fun _ ↦ false) (A (Derived.tags w.1)) (lim _) room inj
  refine Iff.trans ?_ ((G d).event_iff hh k i K e F w.1 inj y (fun _ ↦ false)
    (A (Derived.tags w.1)) (lim _) room (sound d)).symm
  refine ⟨fun hit ↦ (ok w.1 _ inj real hit.1).mp hit.2,fun covered ↦ ?_⟩
  obtain ⟨r,test,_⟩ := id covered
  have hit := sound d r _ test
  exact ⟨hit,(ok w.1 _ inj real hit).mpr covered⟩

end

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Sampler.Bucket (half)
open Training (label draw)
open Lottery.Retry (mean)
open Phase.Private (count)

open Adaptive (Listing axisRate)
open Notice (transform)
open Family (cut)
open RandomBits (clipped clipped_pos clipped_le)
open Records.Digits (full)
open Residual (Amount magnitude)
open scoped ENNReal

noncomputable def chosen (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count (bundle S m q r N) z))
    (i : Wide.Slot (q z)) (x : Draw (P z) (m z) (q z) (H z)) :=
  let y := split S m q r N z a
  let v := label S m q r N z y.1
  let pk := Intake.initial x
  unique (candidates S T N z k v.1 i v.2 (Derived.tags x) pk (fun u ↦ (S.K z).sk (pk u))) y.2.val

def event (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count (bundle S m q r N) z))
    (i : Wide.Slot (q z)) (x : Draw (P z) (m z) (q z) (H z)) (t : Transcript (User (m z))) :=
  Function.Injective (Wide.table x) ∧
    chosen S T N z k a i x = some (Training.allowed (q z) k t) ∧ Cuts.Full (pos z) k i t

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def played (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) (z k : Nat) (a : Fin (count (bundle S m q r N) z))
    (i : Wide.Slot (q z)) : Bool → ℝ :=
  axisRate (pos z) (S.K z) (S.e z) (transform S m q z) k
    (flexPlayer (actor S N T) a.val z) i (S.S z)
    (fun x t ↦ Screen.Accept k i.val t ∧ event S T N z k a i x t)

noncomputable def reward (S : Setup P bits) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ i, diff (played S T N z k a i)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem compare (p : Inputs S W m q r) (hk : HKR S W) (T : Phase.Private.Tagged P bits m q σ r)
    (N : Nat → Nat) :
    Residual.Close (cut q (reward S T N))
      (cut q (Intake.earned S (Porch.projected S (survey S T N))
        (chosenPlan m q (bundle S m q r N)) (fun _ ↦ actor S N T))) := by
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k hp ↦ ?_
  apply Records.mean_bound (Phase.Private.positive (bundle S m q r N) z)
  intro a i
  let j := clipped q z k
  let Y := Porch.projected S (survey S T N) z j a i
  let G := chosenPlan m q (bundle S m q r N)
  have sound : Moving.Sound G := Moving.gated_sound _ _
  refine difference Y (pos z) j i (flexPlayer (actor S N T) a.val z) (S.S z)
    (Notice.branch G z j a i) (S.K z) (S.e z) (transform S m q z)
    (Select.Meter.Actor.tagged_limit (Phase.Private.fix (actor S N T) a.val) z) (Nat.lt_succ_self _)
    (fun d ↦ (sound z j (clipped_pos q z hp) (clipped_le q z k)
      (Extra.join (bundle S m q r N) (width m q) z (a,d)) i).1)
    (event S T N z j a i) ?_
  intro x t inj run hit
  exact (and_iff_right inj).trans
    (covered_iff m q (bundle S m q r N) z j a i (chosen S T N z j a i x) t run hit).symm

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
