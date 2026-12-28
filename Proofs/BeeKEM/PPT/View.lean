module

public import Proofs.BeeKEM.PPT.Core

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Levels Levels.Family Levels.Family.Disclosure
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped clipped_le clipped_pos)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

theorem flex_ready (S : Setup P bits) (pq : PolyBound q) (fast : FlexFast T) :
    FlexReady (flexView S T) := by
  obtain ⟨⟨_,pp,start⟩,_,pa,old⟩ := fast
  have inner := Redact.price_poly (pq.add (PolyBound.const 2)) pa
  exact ⟨⟨_,(pp.add (PolyBound.const 2)).add (PolyBound.const 2),fun _ z j ↦
      Nat.add_le_add_right (Nat.add_le_add_right (start z j) 2) 2⟩,
    _,Veil.fee_poly (pq.add (PolyBound.const 1)) inner (PolyBound.const 1),fun a z j ↦
      Veil.fits (Redact.fits (old z j) ((window q a).cap z))
        (Veil.quiet_paid _) ((window q a).win z)⟩

theorem raw_ready (S : Setup P bits) (pq : PolyBound q) (fast : RawFast q A) :
    RawReady q (rawView S q A) := by
  obtain ⟨⟨_,pp,start⟩,_,pa,old⟩ := fast
  have inner := Redact.price_poly (pq.add (PolyBound.const 2)) pa
  exact ⟨⟨_,(pp.add (PolyBound.const 2)).add (PolyBound.const 2),fun _ z j ↦
      Nat.add_le_add_right (Nat.add_le_add_right (start z j) 2) 2⟩,
    _,Veil.fee_poly (pq.add (PolyBound.const 1)) inner (PolyBound.const 1),fun a z j ↦
      Veil.bound (Redact.within (old z j) ((window q a).cap z))
        (Veil.quiet_paid _) ((window q a).win z)⟩

theorem window_clipped (q : Nat → Nat) (z k : Nat) (hk : 1 ≤ k) :
    (window q (clipped q z k)).win z = clipped q z k := by
  change clipped q z (max 1 (clipped q z k)) = _
  rw [max_eq_right (clipped_pos q z hk)]
  exact min_eq_left (clipped_le q z k)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z}

theorem flex_value (S : Setup P bits) (T : Tagged P bits m q σ r) (z k : Nat) (hk : 1 ≤ k) :
    totalFlex hh S (flexView S T (clipped q z k)) z k =
      PublicKeys.flexValue hh S T z (clipped q z k) (Veil.quiet _) := by
  rw [Disclosure.flex_capped hh S (flexView S T (clipped q z k)) z k]
  have eq := (Disclosure.flex_curve hh S
    (PublicKeys.tagged S.fill (window q (clipped q z k)) T)
    (window q (clipped q z k)).win z (quiet m)).trans
      (PublicKeys.flex_value hh S T (window q (clipped q z k)) z (Veil.quiet _))
  rw [window_clipped q z k hk] at eq
  exact eq

theorem raw_value (S : Setup P bits) (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (z k : Nat) (hk : 1 ≤ k) :
    totalRaw m q h hh S (rawView S q A (clipped q z k)) z k =
      PublicKeys.rawValue hh S q A z (clipped q z k) (Veil.quiet _) := by
  rw [Disclosure.raw_capped (q := q) hh S (rawView S q A (clipped q z k)) z k]
  have eq := (Disclosure.raw_curve (q := q) hh S
    (PublicKeys.original S.fill (window q (clipped q z k)) A)
    (window q (clipped q z k)).win z (quiet m)).trans
      (PublicKeys.raw_value hh S A (window q (clipped q z k)) z (Veil.quiet _))
  rw [window_clipped q z k hk] at eq
  exact eq

theorem flex_equal (S : Setup P bits)
    (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1))
    (z k : Nat) (hk : 1 ≤ k) :
    totalFlex hh S (flexView S T (clipped q z k)) z k = totalFlex hh S T z k := by
  rw [flex_value S T z k hk, Disclosure.flex_capped hh S T z k]
  unfold PublicKeys.flexValue totalFlex Phase.Randomize.avg
  apply congrArg Lottery.Retry.mean
  funext i
  have same (ids : Wide.Slot (q z) → (P z).PK) :
      Redact.player (S.fill z) (Veil.quiet _) (flexPlayer T i.val z ids) =
        flexPlayer T i.val z ids := (only z i.val ids).independent _ _
  simp only [same,Residual.flexTotal]

theorem raw_equal (S : Setup P bits)
    (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1))
    (z k : Nat) (hk : 1 ≤ k) :
    totalRaw m q h hh S (rawView S q A (clipped q z k)) z k = totalRaw m q h hh S A z k := by
  rw [raw_value S q A z k hk, Disclosure.raw_capped (q := q) hh S A z k]
  unfold PublicKeys.rawValue totalRaw Phase.Randomize.avg
  apply congrArg Lottery.Retry.mean
  funext i
  have same : Redact.player (S.fill z) (Veil.quiet _) (rawPlayer q A i.val z) =
      rawPlayer q A i.val z := (only z i.val).independent _ _
  simp only [same,Residual.rawTotal]

end Proofs.BeeKEM.Security.PPT
