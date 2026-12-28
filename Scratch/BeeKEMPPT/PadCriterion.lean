import Scratch.BeeKEMPPT.PadOneLaw
import Scratch.BeeKEMPPT.Research.cancellation.PadApart
import Scratch.BeeKEMPPT.Research.moments.PadBridge

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

theorem minus_iff {f g : ℕ → ℝ} (hg : Crypto.Negligible (fun z ↦ ‖g z‖₊)) :
    Crypto.Negligible (fun z ↦ ‖f z - g z‖₊) ↔ Crypto.Negligible (fun z ↦ ‖f z‖₊) := by
  constructor
  · intro h
    refine Crypto.negligible_of_le (h.add hg) fun z ↦ ?_
    simpa only [sub_add_cancel,Pi.add_apply] using nnNorm_add_le (f z - g z) (g z)
  intro h
  exact Crypto.negligible_of_le (h.add hg) fun z ↦ nnNorm_sub_le _ _

theorem follows {f g : ℕ → ℝ} (hf : Crypto.Negligible (fun z ↦ ‖f z‖₊))
    (hfg : Crypto.Negligible (fun z ↦ ‖f z - g z‖₊)) :
    Crypto.Negligible (fun z ↦ ‖g z‖₊) :=
  (minus_iff hf).mp (by
    have e (z : ℕ) : ‖g z - f z‖₊ = ‖f z - g z‖₊ := by
      rw [← neg_sub,nnNorm_neg]
    simp_rw [e]
    exact hfg)

theorem criterion :
    (∀ {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
      (p : Inputs S W m q r), Boxes p → HKR S W → SingleCPA S W → Negligible S.honestError →
      ∀ (Z : Scalar.Test → Bool) (u : ℕ → ℕ), Scalar.Time Z →
        ComputableInPolyTime u encUnary encUnary →
        Crypto.Negligible (fun z ↦ ‖Scalar.mean S W Z u z‖₊)) ↔
    (∀ {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
      (p : Inputs S W m q r), Boxes p → HKR S W → SingleCPA S W → Negligible S.honestError →
      ∀ (T : Test → Bool) (u : ℕ → ℕ), Time T → ComputableInPolyTime u encUnary encUnary →
        Crypto.Negligible (fun z ↦ ‖together S W T u z - apart S W T u z‖₊)) := by
  constructor
  · intro h P bits m q r S W _ _ _ _ _ _ _ _ _ _ p box hk se err T u ht hu
    apply (minus_iff (apart_negligible p T u hk se ht hu)).mpr
    obtain ⟨Z,hz,eq⟩ := Bridge.exists_scalar p T u hk ht hu
    exact follows (h p box hk se err Z u hz hu) eq
  intro h P bits m q r S W _ _ _ _ _ _ _ _ _ _ p _ hk se err Z u hz hu
  have un : ComputableInPolyTime unit encUnary encUnary := .const 1
  obtain ⟨n,hn,box,room,hk',se',err'⟩ := Scalar.qualify p hk se err un un
  let H := Record.Machine.bundle S W unit unit n
  let pp := inputs p (Record.Machine.program p un un hn) hn
  let T := lifted bits unit unit n (one Z)
  have ht : Time T := lifted_time p.size.secret un un hn (one_time hz)
  have pos : Crypto.Negligible (fun z ↦ ‖together (setup S H) (wire S H W) T u z‖₊) :=
    (minus_iff (apart_negligible pp T u hk' se' ht hu)).mp (h pp box hk' se' err' T u ht hu)
  have eq (z) : together (setup S H) (wire S H W) T u z = Scalar.mean S W Z u z :=
    (together_lift S W z (room z) id (one Z) u).trans (mean_one S W Z z u)
  simp_rw [eq] at pos
  exact pos

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
