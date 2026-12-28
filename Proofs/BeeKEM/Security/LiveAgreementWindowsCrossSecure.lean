module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open VCD.Input.Training
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r B : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

open Oracle
open Residual (magnitude)
open Lottery.Retry (mean_const)
open Wide.Select.Common

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh S f X}

theorem Enough.universal (ok : Enough hh S f X r B)
    {z a : Nat} (lo : 1 ≤ a) (hi : a ≤ q z+2) (j : Fin (Private.count r z))
    (p : Nat) (le : B z ≤ p) (n : Nat) :
    Last.rejected (protocol S hh m q z) (S.S z) (f z) (X j.val z) a p n = 0 := by
  obtain ⟨fit,yes⟩ := ok _ _ lo hi j
  have full (ω : Fin n → Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :
      Panel.pass (q z) a p (fun i ↦ Last.front a (Joint.run a (protocol S hh m q z)
        (f z) (X j.val z) (ω i) false)) = true := by
    apply Panel.pass_iff.mpr
    have good := Panel.pass_iff.mp (fit.pass (histories_real hh S f X _ _ _) yes
      (fun i ↦ Last.front a (Joint.run a (protocol S hh m q z)
        (f z) (X j.val z) (ω i) false)) (by rintro _ ⟨i,rfl⟩; exact Set.mem_range_self _))
    exact ⟨good.1,good.2.trans le⟩
  simp [Last.rejected,full]

theorem Enough.rare (ok : Enough hh S f X r B) (pB : PolyBound B) :
    Last.Rare hh S f r X := by
  obtain ⟨i,large⟩ := VCD.dominates pB
  refine ⟨i,fun d ↦ ⟨_,Negligible.zero,fun z k hk ↦ ?_⟩⟩
  have good (j : Fin (Private.count r z)) := ok.universal (z := z)
    (cap_pos (q z+1) hk) (cap_le _ _) j _ (large z)
      (Panel.draws m q (Panel.double (VCD.budget i)) d z)
  simp [magnitude,Last.frequency,Randomize.avg,Cap.amount,good,mean_const (Private.positive r z)]

theorem Enough.rareWindow (ok : Enough hh S f X r B) (pB : PolyBound B)
    (Y : Panel.Players P bits m q) (run : ∀ a j z, Y a j z = Last.restrictPlayer a (X j z)) :
    Panel.RareWindow hh S.K S.e S.S f r Y :=
  (Last.rare_iff hh S f r X Y run).mp (ok.rare pB)

section Security

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (hh S) (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)
    {unit : Nat → Nat}
    (ok : S.Fast) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pB : PolyBound B)
    (correct : Negligible S.error)

include ok pm pq ph pr pu pB correct

theorem raw_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Original.sharedClass S.T (Window.raw hh S room (Last.plainOnly q A) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass S.T (Window.raw hh S room (Last.plainOnly q A) unit)))
    (out : RandomBits.Unary.Root S.S S.T q S.e
      (RandomBits.Original.publicClass S.T (Window.raw hh S room (Last.plainOnly q A) unit)))
    (active : RawFast q A)
    (fronts : Enough (q := q) hh S (fun _ ↦ Data.unchanged)
      (fun j z _ ↦ rawPlayer q A j z) r B) :
    RawSecure hh S A q :=
  Last.raw_main hh S room A ok pm pq ph pr pu correct hk se out active (fronts.rare pB)

theorem flex_main
    (hk : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
      (RandomBits.Tagged.sharedClass S.T (Window.flex hh S room (Last.tagOnly T) unit))))
    (se : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass S.T (Window.flex hh S room (Last.tagOnly T) unit)))
    (active : FlexFast T)
    (fronts : Enough hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
      (flexPlayer T) r B) :
    FlexSecure hh S T :=
  Last.flex_main hh S room T ok pm pq ph pr pu correct hk se active (fronts.rare pB)

end Security
end Observe.Windows.Cross.Projection

end Proofs.BeeKEM.Security.Live.Agreement
