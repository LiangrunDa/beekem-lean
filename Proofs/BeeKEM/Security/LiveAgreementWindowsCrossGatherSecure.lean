module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherFamily
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

namespace Adaptive

open MeasureTheory Batch.Path Wide.Select.Common Oracle
open Phase.Learning.BatchFit
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {unit u : Nat → Nat}

variable (C : Directory m L) (pos : ∀ z, 0 < L z)

structure RawGames (q unit : Nat → Nat) (A : Plain P bits m L r σ) : Prop where
  shared : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
    (RandomBits.Original.sharedClass S.T
      (Book.raw (agenda C pos q) hh S (Last.plainOnly q (direct C A)) unit)))
  encryption : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
    (RandomBits.Original.encryptionClass S.T
      (Book.raw (agenda C pos q) hh S (Last.plainOnly q (direct C A)) unit))
  root : RandomBits.Unary.Root S.S S.T q S.e
    (RandomBits.Original.publicClass S.T
      (Book.raw (agenda C pos q) hh S (Last.plainOnly q (direct C A)) unit))

structure FlexGames (unit : Nat → Nat) (T : TaggedChoices P bits m L r q σ) : Prop where
  shared : RandomBits.Unary.HKR S.S S.T q (RandomBits.RoundTrip.includeTest S.T S.e
    (RandomBits.Tagged.sharedClass S.T
      (Book.flex (agenda C pos q) hh S (Last.tagOnly (tagged C T)) unit)))
  encryption : RandomBits.Unary.CPA S.S S.T q (Atomic.length P bits)
    (RandomBits.Tagged.encryptionClass S.T
      (Book.flex (agenda C pos q) hh S (Last.tagOnly (tagged C T)) unit))

variable (room : ∀ z, Nat.clog 2 (q z+2) < h z) (ok : S.Fast)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound r) (pu : PolyBound unit) (pL : PolyBound L) (cost : PolyBound u)
    (correct : Negligible S.error)
include room ok pm pq ph pr pu pL cost correct

theorem raw_secure {A : Plain P bits m L r σ} (paid : Paid C q u A)
    (games : RawGames hh S C pos q unit A) :
    RawSecure hh S (direct C A) q :=
  (agenda C pos q).raw_all hh S (direct C A) room ok pm pq ph pr pu pL
    (Gather.fast C pos pm pq pL) correct games.shared games.encryption games.root
    (paid.direct_fast pq cost) (paid.raw.raw_all hh S pos)

theorem flex_secure {T : TaggedChoices P bits m L r q σ} (paid : Paid C q u T)
    (games : FlexGames hh S C pos unit T) :
    FlexSecure hh S (tagged C T) :=
  (agenda C pos q).flex_all hh S (tagged C T) room ok pm pq ph pr pu pL
    (Gather.fast C pos pm pq pL) correct games.shared games.encryption
    (paid.tagged_fast pq cost) (paid.flex.flex_all hh S pos)

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
