module

public import Proofs.BeeKEM.Security.PhasePrivateBinarySeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

open Window.Extra (join expand width)

variable (s : Nat → Nat)

theorem raw_expand (A : Nat → Original P bits m σ r)
    (pr : PolyBound r) (ps : PolyBound s) (active : RawReady q A) :
    RawReady q (fun a ↦ expand s (A a)) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,cost⟩ := active
  exact ⟨⟨_,pp.add ((pr.add ps).add (PolyBound.const 5)),
    fun a z j ↦ Nat.add_le_add_right (setup a z _) _⟩,u,pu,fun a z _ ↦ cost a z _⟩

theorem flex_expand (T : Nat → Tagged P bits m q σ r)
    (pr : PolyBound r) (ps : PolyBound s) (active : FlexReady T) :
    FlexReady (fun a ↦ expand s (T a)) := by
  obtain ⟨⟨p,pp,setup⟩,u,pu,cost⟩ := active
  exact ⟨⟨_,pp.add ((pr.add ps).add (PolyBound.const 5)),
    fun a z j ↦ Nat.add_le_add_right (setup a z _) _⟩,u,pu,fun a z _ ↦ cost a z _⟩

variable (H : Book m q L W) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (Y : Training.Panel.Players P bits m q)
    (A : Nat → Original P bits m σ r) (T : Nat → Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def failed (z k : Nat) (i : Fin (count r z)) (v : Fin (count s z)) : ℝ :=
  let a := clipped q z k
  (law (Wide.draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real {ω |
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a i.val z) ω false
    Game.Accept a true t ∧ ¬ H.Pass (join r s z (i,v)).val z a t}

noncomputable def loss : Amount :=
  fun z k ↦ mean fun i ↦ mean (failed s H hh S f r Y z k i)

theorem loss_nn (z k : Nat) : 0 ≤ loss s H hh S f r Y z k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem split (Z : Training.Panel.Players P bits m q)
    (play : ∀ a z i v, Z a (join r s z (i,v)).val z = Y a i.val z) :
    Randomize.avg (count (Window.Extra.width r s)) (omission H hh S f Z) = loss s H hh S f r Y := by
  funext z k
  unfold Randomize.avg
  rw [Window.Extra.split]
  simp only [omission,Cap.amount,play]
  rfl

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {r}

variable {unit : Nat → Nat}
    (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pr : PolyBound r) (ps : PolyBound s) (pu : PolyBound unit) (pL : PolyBound L) (fast : H.Fast)

include room ok pm pq ph pr ps pu pL fast

theorem raw_extra (params : RawInputs H hh S (fun a ↦ expand s (A a)) unit)
    (active : RawReady q A) :
    UpTo (deficit (fun z k ↦ totalRaw m q h hh S (A (clipped q z k)) z k))
      (magnitude (loss s H hh S (fun _ ↦ Data.unchanged) r
        (fun a j z _ ↦ rawPlayer q (A a) j z))) := by
  have step := raw_side H hh S (fun a ↦ expand s (A a)) room ok pm pq ph
    (pr.add ps) pu pL fast params (raw_expand s A pr ps active)
  simp only [Window.Extra.raw_total] at step
  rw [split s H hh S (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z)
    (fun a j z _ ↦ rawPlayer q (expand s (A a)) j z)
    (fun a z i v ↦ funext fun _ ↦ Window.Extra.raw_play s (A a) q z i v)] at step
  exact step

theorem flex_extra (params : FlexInputs H hh S (fun a ↦ expand s (T a)) unit)
    (active : FlexReady T) :
    UpTo (deficit (fun z k ↦ totalFlex hh S (T (clipped q z k)) z k))
      (magnitude (loss s H hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
        (fun a ↦ flexPlayer (T a)))) := by
  have step := flex_side H hh S (fun a ↦ expand s (T a)) room ok pm pq ph
    (pr.add ps) pu pL fast params (flex_expand s T pr ps active)
  simp only [Window.Extra.flex_total] at step
  rw [split s H hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
    (fun a ↦ flexPlayer (T a)) (fun a ↦ flexPlayer (expand s (T a))) (fun a z ↦ Window.Extra.flex_play s (T a) z)] at step
  exact step

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
