module

public import Proofs.BeeKEM.PPT.Frontier.ClientSecurity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal

include b hk se

theorem FlexClient.uncovered (client : FlexClient (channel S W m) W T)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary) :
    UpTo (flexKI S (Varying.positive q) T)
      (magnitude (Phase.Randomize.avg (count r) (H.uncovered (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T)))) := by
  have bound := audit_flex_up (bounded p.size.members) (bounded p.size.queries) H
    (bounded time) (Last.tagOnly T)
    (fun c ↦ ((client.simulate_last b rows c).work b time).gaps hk se)
  rw [Last.flex_ki, H.fold_last (Varying.positive q) S _ r
    (fun a ↦ flexPlayer (Last.tagOnly T a)) (flexPlayer T)
    (fun a j ↦ Actor.tagged_limit (fix (Last.tagOnly T a) j))
    (fun a j z ↦ funext fun t ↦ Last.fixed_flex a T j z t)] at bound
  exact bound

include ph room small in
theorem FlexClient.secure_of_approximation (client : FlexClient (channel S W m) W T)
    (test : ∀ d, ∃ (L w : Nat → Nat) (H : Book m q L w),
      ComputableInPolyTime L encUnary encUnary ∧ Nonempty (Inspect.RowsCode r H) ∧
      Accuracy d (magnitude (Phase.Randomize.avg (count r) (H.uncovered (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer T))))) :
    FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  apply UpTo.all
  intro d
  obtain ⟨L,w,H,time,⟨rows⟩,acc⟩ := test d
  exact ⟨_,acc,client.uncovered b hk se rows time⟩

include out

theorem RawClient.uncovered (client : RawClient (channel S W m) q D)
    (rows : Inspect.RowsCode r H) (time : ComputableInPolyTime L encUnary encUnary) :
    UpTo (rawKI S (Varying.positive q) D q)
      (magnitude (Phase.Randomize.avg (count r) (H.uncovered (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q D j z)))) := by
  have bound := audit_raw_up (bounded p.size.members) (bounded p.size.queries) H
    (bounded time) (Last.plainOnly q D)
    (fun c ↦ ((client.simulate_last b rows c).work b time).gaps hk se out)
  rw [Last.raw_ki, H.fold_last (Varying.positive q) S _ r
    (fun a j z _ ↦ rawPlayer q (Last.plainOnly q D a) j z) (fun j z _ ↦ rawPlayer q D j z)
    (fun a j z _ ↦ Actor.originals_limit q (fix (Last.plainOnly q D a) j) z)
    (fun a j z ↦ funext fun _ ↦ Last.fixed_raw a D q j z)] at bound
  exact bound

include ph room small in
theorem RawClient.secure_of_approximation (client : RawClient (channel S W m) q D)
    (test : ∀ d, ∃ (L w : Nat → Nat) (H : Book m q L w),
      ComputableInPolyTime L encUnary encUnary ∧ Nonempty (Inspect.RowsCode r H) ∧
      Accuracy d (magnitude (Phase.Randomize.avg (count r) (H.uncovered (Varying.positive q) S
      (fun _ ↦ Data.unchanged) (fun j z _ ↦ rawPlayer q D j z))))) :
    RawSecure hh S D q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  apply UpTo.all
  intro d
  obtain ⟨L,w,H,time,⟨rows⟩,acc⟩ := test d
  exact ⟨_,acc,client.uncovered b hk se out rows time⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
