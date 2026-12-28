module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherChoices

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

open Cost (Tick)

namespace Adaptive

variable {u : Nat → Nat} {I : Nat → Type}

abbrev Entries (P : Nat → Suite) (bits m L r : Nat → Nat) (σ I : Nat → Type) :=
  ∀ z, Fin (Private.count r z) → I z → Tick (Choice (P z) (bits z) (m z) (L z) (σ z))

abbrev Plain (P : Nat → Suite) (bits m L r : Nat → Nat) (σ : Nat → Type) :=
  Entries P bits m L r σ (fun _ ↦ Unit)

abbrev TaggedChoices (P : Nat → Suite) (bits m L r q : Nat → Nat) (σ : Nat → Type) :=
  Entries P bits m L r σ (fun z ↦ Wide.Slot (q z) → (P z).PK)

abbrev States (m : Nat → Nat) (σ : Nat → Type) := fun z ↦ Cursor (m z) (σ z)

def Paid (C : Directory m L) (q u : Nat → Nat) (A : Entries P bits m L r σ I) :=
  ∀ z i v, allowed (C z) (A z i v) (q z+1) (u z)

def direct (C : Directory m L) (A : Plain P bits m L r σ) :
    Original P bits m (States m σ) r := fun z i ↦ emit (C z) (A z i ())

def tagged (C : Directory m L) (A : TaggedChoices P bits m L r q σ) :
    Tagged P bits m q (States m σ) r :=
  fun z i ↦ ⟨fun tags ↦ emit (C z) (A z i tags),3⟩

variable {C : Directory m L} {A : Plain P bits m L r σ} {T : TaggedChoices P bits m L r q σ}

theorem Paid.direct_fast (ok : Paid C q u A) (pq : PolyBound q) (pu : PolyBound u) :
    RawFast q (direct C A) :=
  ⟨⟨_,fee_poly pq pu,fun z i ↦ (ok z i ()).steps⟩,
    _,fee_poly pq pu,fun z i ↦ (ok z i ()).within⟩

theorem Paid.tagged_fast (ok : Paid C q u T) (pq : PolyBound q) (pu : PolyBound u) :
    FlexFast (tagged C T) :=
  ⟨⟨_,PolyBound.const 3,fun _ _ ↦ le_rfl⟩,
    _,fee_poly pq pu,fun z i tags ↦ ⟨(ok z i tags).steps,(ok z i tags).within⟩⟩

theorem Paid.raw (ok : Paid C q u A) :
    Uses (q := q) (fun j z _ ↦ rawPlayer q (direct C A) j z) C r := by
  intro z i _
  change Follows (C z) ((Private.fix (direct C A) i.val z).player (q z+1))
  rw [Private.fix_eq]
  exact (ok z i ()).follows

theorem Paid.flex (ok : Paid C q u T) :
    Uses (flexPlayer (tagged C T)) C r := by
  intro z i tags
  change Follows (C z) (((Private.fix (tagged C T) i.val z) tags).value.player (q z+1))
  rw [Private.fix_eq]
  exact (ok z i tags).follows

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
