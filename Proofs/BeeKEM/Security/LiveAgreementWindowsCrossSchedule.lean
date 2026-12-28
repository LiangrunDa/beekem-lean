module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossRequests
public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossSecure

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

namespace Script.Requests
variable {L : Nat → Nat} {d : Nat}

abbrev Schedules (m L : Nat → Nat) := Nat → ∀ z, Nat → Schedule (m z) (L z)

variable (R : Schedules m L)

def priceAt (q L : Nat → Nat) (d : Nat) (z : Nat) := price (q z) (L z) d

def compile (q : Nat → Nat) (d : Nat) : Plans m q (priceAt q L d) :=
  fun j z a ↦ Catalog.compile (catalog (R j z a)) (q z) d

theorem positive (q : Nat → Nat) (d : Nat) (pos : ∀ z, 0 < L z) (z : Nat) :
    0 < priceAt q L d z :=
  Nat.mul_pos (pos z) (pow_pos (by omega) _)

def agenda (q : Nat → Nat) (d : Nat) (pos : ∀ z, 0 < L z) :=
  book (compile R q d) (positive q d pos)

theorem agenda_fast (d : Nat) (pos : ∀ z, 0 < L z)
    (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) :
    (agenda R q d pos).Fast :=
  book_fast _ _ pm pq (price_poly pq pL d) (fun _ _ _ ↦ Catalog.small _ _ _)

def Verified (r : Nat → Nat) (d : Nat) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ v,
    Listed (R j.val z a) (X j.val z v) ∧ Checked (q z) d a (X j.val z v)

variable {R X}

theorem Verified.includes (ok : Verified X R r d)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1))
    (z a : Nat) (lo : 1 ≤ a) (hi : a ≤ q z+2) (j : Fin (Private.count r z)) :
    (compile R q d j.val z a).Includes (histories hh S f X j.val z a) := by
  refine Catalog.includes ?_ (histories_len hh S f X j.val z a (lim _ _))
  rintro _ ⟨ω,rfl⟩
  obtain ⟨hit,pass⟩ := ok z a lo hi j (Derived.tags ω.1)
  exact hit.follows pass (protocol S hh m q z) (f z) ω (fun _ ↦ false)

theorem Verified.clear (ok : Verified X R r d)
    (z a : Nat) (lo : 1 ≤ a) (hi : a ≤ q z+2) (j : Fin (Private.count r z)) :
    VCD.Clear (q z) a (histories hh S f X j.val z a) := by
  rintro _ ⟨ω,rfl⟩
  exact ((ok z a lo hi j (Derived.tags ω.1)).2.actual
    (protocol S hh m q z) (f z) ω (fun _ ↦ false)).2

theorem Verified.all (ok : Verified X R r d)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1)) (pos : ∀ z, 0 < L z) :
    (agenda R q d pos).All hh S f r X :=
  book_all hh S f X _ _ (ok.includes hh S f lim) (ok.clear hh S f)

theorem Verified.enough (ok : Verified X R r d)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1)) (pos : ∀ z, 0 < L z) :
    Enough hh S f X r (priceAt q L d) :=
  fun z a lo hi j ↦
    ⟨(ok.includes hh S f lim z a lo hi j).compact (positive q d pos z),ok.clear hh S f z a lo hi j⟩

variable (A : Original P bits m σ r) (U : Tagged P bits m q σ r)

theorem raw_all
    (ok : Verified (q := q) (fun j z _ ↦ rawPlayer q A j z) R r d) (pos : ∀ z, 0 < L z) :
    (agenda R q d pos).RawAll hh S r A :=
  ok.all hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ Actor.originals_limit q (Private.fix A j) z) pos

theorem flex_all (ok : Verified (flexPlayer U) R r d) (pos : ∀ z, 0 < L z) :
    (agenda R q d pos).FlexAll hh S r U :=
  ok.all hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (fun j ↦ Actor.tagged_limit (Private.fix U j)) pos

end Script.Requests

end Observe.Windows.Cross.Projection

end Proofs.BeeKEM.Security.Live.Agreement
