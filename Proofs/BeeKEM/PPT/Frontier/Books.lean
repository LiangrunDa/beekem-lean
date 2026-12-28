module

public import Proofs.BeeKEM.PPT.Frontier.Transfer
public import Proofs.BeeKEM.PPT.Covered
public import Proofs.BeeKEM.PPT.Mirror
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {C : Local}
    {T : Phase.Private.Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {hh : ∀ z, 0 < h z}
open Live.Wide.Select.Common Oracle Phase.Private.Window
open ComputableInPolyTime
open Residual (magnitude)

variable {Q L w : Nat → Nat}

theorem Sizes.positions (s : Sizes S m q r) (rows : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (Phase.Private.slots r (Phase.width bits q (fun _ ↦ 1) L) q)
      encUnary encNat := by
  have n := unary_add' s.queries (.const 1)
  have tapes := binary_two_pow.comp (unary_mul' s.secret n)
  have cols := binary_mul' (binary_mul' (.const 1) tapes) (unary_to_binary.comp rows)
  exact binary_mul' (binary_mul' (binary_two_pow.comp s.privateBits) cols) (unary_to_binary.comp n)

theorem Sizes.mirror (s : Sizes S m q r) (d : Nat) :
    ComputableInPolyTime (mirrorRows m q d) encUnary encUnary := by
  have n := unary_add' s.queries (.const 2)
  have start := unary_mul' (unary_add' s.members (.const 1)) (.const 2)
  exact unary_mul' (.const 2) ((unary_pow d).comp (unary_mul' start (unary_mul' n n)))

theorem Sizes.checkpoints (s : Sizes S m q r) :
    ComputableInPolyTime (fun z ↦ q z + 2) encUnary encUnary :=
  unary_add' s.queries (.const 2)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

section
variable {p : Inputs S W m q r} {pos : ComputableInPolyTime Q encUnary encNat}

theorem FlexWork.gaps
    {D : Flex.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
      (sizes m q (Varying.height q)) Q}
    {V : Flex.Machine.Devices D}
    (work : FlexWork p pos V) (hk : HKR S W) (se : SingleCPA S W) : FlexGaps S q V := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact ⟨indexed_key (key_windows p.size p.good hk work.1.compile),
    indexed_cipher (cipher_windows p.size p.good se (work.2.compile (pad_time p.size p.good)))⟩

theorem RawWork.gaps
    {D : Direct.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
      (sizes m q (Varying.height q)) Q}
    {V : Compile.Original.Devices D}
    (work : RawWork p pos V) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W) :
    RawGaps S q V := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  exact ⟨indexed_key (key_windows p.size p.good hk work.1.compile),
    indexed_cipher (cipher_windows p.size p.good se (work.2.1.compile (pad_time p.size p.good))),
    indexed_root (root_windows p.size p.good out work.2.2.compile)⟩

end

variable (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
    (H : Book m q L w) (rows : ComputableInPolyTime L encUnary encUnary)
include p hk se ph room small

theorem via_book_tagged
    (work : FlexWork p (p.size.positions rows) (listedFlex H S (fun _ ↦ T)))
    (left : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)))) :
    FlexSecure hh S T :=
  book_flex (bounded p.size.members) (bounded p.size.queries) ph room small H (bounded rows)
    (work.gaps hk se) left

theorem via_book_original (out : Root S W)
    (work : RawWork p (p.size.positions rows) (listedRaw H S (fun _ ↦ A)))
    (left : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q A j z)))) :
    RawSecure hh S A q :=
  book_raw (bounded p.size.members) (bounded p.size.queries) ph room small H (bounded rows)
    (work.gaps hk se out) left

end Proofs.BeeKEM.Security.PPT.Frontier
