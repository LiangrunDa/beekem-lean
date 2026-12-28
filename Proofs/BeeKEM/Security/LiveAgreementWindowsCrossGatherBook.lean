module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherTable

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

abbrev Directory (m L : Nat → Nat) := ∀ z, Fin (L z) → Roster (m z)

variable (C : Directory m L) (pos : ∀ z, 0 < L z)

def compiled (q : Nat → Nat) : Plans m q L :=
  fun _ z _ ↦ table (C z) (q z)

def agenda (q : Nat → Nat) := book (compiled C q) pos

theorem fast (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L) :
    (agenda C pos q).Fast :=
  book_fast _ _ pm pq pL (fun _ _ _ ↦ small _ _)

def Uses (r : Nat → Nat) : Prop :=
  ∀ z (j : Fin (Private.count r z)) v, Follows (C z) (X j.val z v)

variable {X C}

theorem Uses.all (test : Uses X C r)
    (bound : ∀ j z v, Game.QueryBound (X j z v) (q z+1)) :
    (agenda C pos q).All hh S f r X := by
  have pass (z a : Nat) (j : Fin (Private.count r z)) :
      ∀ t ∈ histories hh S f X j.val z a,
      (∃ c, (table (C z) (q z)).Matches c t) ∧
        Common.clear (q z) (Common.all (m z)) a t = true := by
    rintro _ ⟨ω,rfl⟩
    exact (test z j (Derived.tags ω.1)).matching (protocol S hh m q z)
      (f z) a (fun _ ↦ false) ω (bound j.val z (Derived.tags ω.1)) a
  exact book_all hh S f X (compiled C q) pos (fun z a _ _ j t mem ↦ (pass z a j t mem).1)
    (fun z a _ _ j t mem ↦ (pass z a j t mem).2)

theorem Uses.raw_all {A : Original P bits m σ r}
    (test : Uses (q := q) (fun j z _ ↦ rawPlayer q A j z) C r) :
    (agenda C pos q).RawAll hh S r A :=
  test.all hh S (fun _ ↦ Data.unchanged) pos
    (fun j z _ ↦ Actor.originals_limit q (Private.fix A j) z)

theorem Uses.flex_all {T : Tagged P bits m q σ r}
    (test : Uses (flexPlayer T) C r) :
    (agenda C pos q).FlexAll hh S r T :=
  test.all hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) pos
    (fun j ↦ Actor.tagged_limit (Private.fix T j))

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
