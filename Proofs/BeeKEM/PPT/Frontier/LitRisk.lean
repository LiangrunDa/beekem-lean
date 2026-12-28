module

public import Proofs.BeeKEM.PPT.Frontier.LitControl

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Phase.Private Phase.Private.Window
open Levels.Family.Disclosure.Reads
open Levels.Family.Disclosure.Reads.FrontierBound (cold risk)
open Levels.Family.Attention (mass)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Residual (magnitude)
open Ranking (fee_pos fee_time)

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {p : Inputs S W m q r} {σ : Nat → Type} {hh : ∀ z, 0 < h z}
    {U : Nat → Tagged P bits m q σ r} {B : Nat → Phase.Private.Original P bits m σ r}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem Ranking.nine_mass_eventually (W : Levels.Family.Attention.Law m) {e : Nat}
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    UniformSmall (mass q W (risk m q e)) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp few
  refine UniformSmall.iff_accuracy.mpr fun _ ↦ ⟨N,fun z hz k _ ↦ ?_⟩
  have eq : risk m q e z (clipped q z k) = fun _ ↦ False := by
    funext t
    exact propext (iff_false_intro fun ⟨_,_,_,many,_⟩ ↦
      Nat.not_succ_le_self 8 (many.trans (hN z hz)))
  rw [mass,eq,(W z _).empty,mul_zero]
  exact zero_le_one

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

include b hk se

theorem FlexControl.risk_close (client : FlexControl (channel S W m) W U) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (fun z k ↦ Many.flexWeights (Varying.positive q) S (U k) z k)
      (FrontierBound.risk m q e))) :
    Residual.Close (fun z k ↦ totalFlex (Varying.positive q) S (U (clipped q z k)) z k)
      (fun z k ↦ Many.flexGap (Varying.positive q) S (U (clipped q z k))
        (cold m q) z (clipped q z k)) := by
  obtain ⟨ε,tiny,close⟩ := client.tail_close b hk se (fee_pos q e) (fee_time p.size e)
  refine FrontierBound.distance ⟨ε,tiny,fun z k pos ↦ ?_⟩ few
  have step := close z k pos
  simp only [magnitude,Ranking.flex_split S (U (clipped q z k)) e z _
    (clipped_pos q z pos) (clipped_le q z k),← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.flex_weight (Varying.positive q) S (U (clipped q z k))
      (FrontierBound.tail_risk m q low) pos))

include out in
theorem RawControl.risk_close (client : RawControl (channel S W m) q B) {e : Nat} (low : 3 ≤ e)
    (few : UniformSmall (mass q (fun z k ↦ Many.rawWeights (Varying.positive q) S (B k) q z k)
      (FrontierBound.risk m q e))) :
    Residual.Close (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S
        (B (clipped q z k)) z k)
      (fun z k ↦ Many.rawGap (Varying.positive q) S (B (clipped q z k)) q
        (cold m q) z (clipped q z k)) := by
  obtain ⟨ε,tiny,close⟩ := client.tail_close b hk se out (fee_pos q e) (fee_time p.size e)
  refine FrontierBound.distance ⟨ε,tiny,fun z k pos ↦ ?_⟩ few
  have step := close z k pos
  simp only [magnitude,Ranking.raw_split S (B (clipped q z k)) q e z _
    (clipped_pos q z pos) (clipped_le q z k),← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.raw_weight (Varying.positive q) S (B (clipped q z k)) q
      (FrontierBound.tail_risk m q low) pos))

include ph room small

theorem FlexClient.cold_iff_of_nine (client : FlexClient (channel S W m) W T)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (Family.cut q (Many.flexGap (Varying.positive q) S T (cold m q)))) := by
  apply Ranking.flex_at_iff ph room small p
  have tiny := Ranking.nine_mass_eventually (e := 3)
    (Many.flexWeights (Varying.positive q) S T) few
  have near := client.control.risk_close b hk se (e := 3) le_rfl tiny
  unfold Family.cut
  exact near

include out in
theorem RawClient.cold_iff_of_nine (client : RawClient (channel S W m) q D)
    (few : ∀ᶠ z in Filter.atTop, q z ≤ 8) :
    RawSecure hh S D q ↔ UniformSmall (magnitude
      (Family.cut q (Many.rawGap (Varying.positive q) S D q (cold m q)))) := by
  apply Ranking.raw_at_iff ph room small p
  have tiny := Ranking.nine_mass_eventually (e := 3)
    (Many.rawWeights (Varying.positive q) S D q) few
  have near := client.control.risk_close b hk se out (e := 3) le_rfl tiny
  unfold Family.cut
  exact near

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
