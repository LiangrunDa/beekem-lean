module

public import Proofs.BeeKEM.PPT.Frontier.PilotTarget

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open Training (Draws side)
open Lottery.Retry (mean mean_const mean_diff)
open Common.Sample (mean_sub mean_le)
open Batch.Path (diff)
open scoped ENNReal
open Classical

private theorem signed_bound {u w n : Nat} (size : 0 < u) (ε : ℝ) (G : Bool → Fin w → Prop)
    (found : Fin u → Bool → Fin w → Prop) (hit : Fin u → Bool → Fin w → Fin n → Prop)
    (eq : ∀ v b x, found v b x ↔ G b x ∧ ∃ j, hit v b x j)
    (bound : ∀ b, (mean fun v ↦ mean fun x ↦
      if G b x ∧ ¬ ∃ j, hit v b x j then (1 : ℝ) else 0) ≤ ε) :
    ENNReal.ofReal |(mean fun v ↦ diff fun b ↦ mean fun x ↦
        if found v b x then (1 : ℝ) else 0) -
      diff (fun b ↦ mean fun x ↦ if G b x then (1 : ℝ) else 0)| ≤ ENNReal.ofReal ε := by
  let all b := mean fun x ↦ if G b x then (1 : ℝ) else 0
  let trial v b := mean fun x ↦ if found v b x then (1 : ℝ) else 0
  let avg b := mean fun v ↦ trial v b
  have gap (b : Bool) : avg b ≤ all b ∧ all b - avg b ≤ ε := by
    constructor
    · refine le_trans (mean_le fun v ↦ ?_) (mean_const size (all b)).le
      refine mean_le fun x ↦ ?_
      by_cases h : G b x <;> by_cases c : ∃ j, hit v b x j <;> simp [eq,h,c]
    refine le_trans ?_ (bound b)
    dsimp only [avg,trial,all]
    rw [← mean_sub size]
    refine mean_le fun v ↦ ?_
    rw [mean_subtract]
    refine mean_le fun x ↦ ?_
    by_cases h : G b x <;> by_cases c : ∃ j, hit v b x j <;> simp [eq,h,c]
  rw [mean_diff trial]
  apply ENNReal.ofReal_le_ofReal
  change |diff avg - diff all| ≤ ε
  rw [diff,diff,abs_sub_le_iff]
  exact ⟨by linarith only [(gap true).1,(gap false).2],
    by linarith only [(gap false).1,(gap true).2]⟩

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Phase.Private.Tagged P bits m q σ r}
    {z k L : Nat} {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)}

theorem one_bound (N : Nat → Nat) (pack : ∀ b, PackedAt S T z k a i b L) :
    ENNReal.ofReal |(mean fun v : Blocks S m q N z ↦ diff fun b ↦ mean fun j : Draws S m q z ↦
        if Found S T N z k a i b v (side S m q z j) then (1 : ℝ) else 0) -
      diff (fun b ↦ mean fun j : Draws S m q z ↦
        if Good S T z k a i b (side S m q z j) then (1 : ℝ) else 0)| ≤
      ENNReal.ofReal ((L : ℝ) / ((N z : ℝ) + 1)) := by
  let w := side S m q z
  exact signed_bound (u := (2 ^ Training.width S m q z)^(N z)) (n := N z) (by positivity)
    ((L : ℝ) / ((N z : ℝ) + 1)) (fun b x ↦ Good S T z k a i b (w x))
    (fun v b x ↦ Found S T N z k a i b v (w x))
    (fun v b x j ↦ Match S T z k a i b (w x)
      (combine (w x) (w (finFunctionFinEquiv.symm v j))))
    (fun _ _ _ ↦ Iff.rfl)
    (fun b ↦ exchange S m q z (N z) (Good S T z k a i b) (Match S T z k a i b)
      (self S T z k a i b) (pack b))

theorem estimate (N : Nat → Nat) (pack : ∀ a i b, PackedAt S T z k a i b L) :
    ENNReal.ofReal |earned S T N z k - total S T z k| ≤
      (↑(q z + 1 : Nat) : ℝ≥0∞) * (ENNReal.ofReal ((L : ℝ) / ((N z : ℝ) + 1)) +
        ENNReal.ofReal ((L : ℝ) / ((N z : ℝ) + 1))) := by
  unfold earned total
  apply Records.mean_bound (Phase.Private.positive r z)
  exact fun a i ↦ (one_bound N (pack a i)).trans (le_add_right le_rfl)

theorem converge (pq : PolyBound q) (ok : Packed S T)
    (small : ∀ e : Nat, UniformSmall (Residual.magnitude (Family.cut q
      (earned S T (FairRows.trialsBase e))))) :
    UniformSmall (Residual.magnitude (Family.cut q (total S T))) := by
  obtain ⟨b,pack⟩ := ok
  have done : Residual.Close (fun _ _ ↦ 0) (Family.cut q (total S T)) := by
    refine Training.converge pq fun a ↦
      ⟨b,Family.cut q (earned S T (FairRows.trialsBase (a+b))),?_,?_⟩
    · apply Residual.Close.symm
      simpa only [Residual.Close,sub_zero] using small (a+b)
    filter_upwards [pack] with z h
    intro k low
    have bound := estimate (FairRows.trialsBase (a+b))
      (h (clipped q z k) (clipped_pos q z low) (clipped_le q z k))
    simpa only [Family.cut,FairRows.trialsBase,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using bound
  simpa only [Residual.Close,sub_zero] using done.symm

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
