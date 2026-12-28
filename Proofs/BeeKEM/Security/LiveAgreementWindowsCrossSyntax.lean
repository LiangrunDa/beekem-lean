module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossSchedule
public import Proofs.BeeKEM.Security.CommonPackSyntaxList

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

section One
variable {M Q K C : Nat}
  {R : Schedule M C} {F : Syntax.Form (User M)}
  {t : Trace M}

def fits (R : Schedule M C) (Q d : Nat) (t : Trace M) : Bool :=
  let roots := maxima Q t
  decide (roots.card ≤ d) &&
    (List.finRange C).any fun c ↦ (roots.sort (· ≤ ·)).all fun i ↦
      Labeling.sameLog (Journal.word i t) (Journal.key (throughRow i (catalog R c)))

theorem fits_iff :
    fits R Q d t = true ↔ Catalog.Follows (catalog R) Q d t := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_finRange,
    true_and,List.all_eq_true,Finset.mem_sort,Labeling.sameLog_iff,Catalog.Follows]

def inspect (R : Schedule M C) (Q d K : Nat) (F : Syntax.Form (User M)) : Bool :=
  F.records.all fun t ↦
    let u := Last.front K t
    fits R Q d u && Common.clear Q (Common.all M) K u

theorem inspect_iff :
    inspect R Q d K F = true ↔
      ∀ v ∈ F.records, Catalog.Follows (catalog R) Q d (Last.front K v) ∧
        Common.clear Q (Common.all M) K (Last.front K v) = true := by
  simp only [inspect,List.all_eq_true,Bool.and_eq_true,fits_iff]

def inspectAll (R : Schedule M C) (Q d : Nat) (F : Syntax.Form (User M)) : Bool :=
  (List.range (Q+2)).all fun k ↦ inspect R Q d (k+1) F

theorem inspectAll_iff :
    inspectAll R Q d F = true ↔ ∀ K, 1 ≤ K → K ≤ Q+2 → inspect R Q d K F = true := by
  rw [inspectAll,List.all_eq_true]
  constructor
  · intro test a lo hi
    cases a with
    | zero => omega
    | succ a => exact test a (List.mem_range.mpr hi)
  exact fun ok k mem ↦ ok _ (Nat.succ_pos _) (List.mem_range.mp mem)

end One

variable (R : Schedules m L)

def Certifies (r : Nat → Nat) (d : Nat) : Prop :=
  ∀ z a, 1 ≤ a → a ≤ q z+2 → ∀ j : Fin (Private.count r z), ∀ v,
    ∃ F : Syntax.Form (User (m z)), F.Allows (X j.val z v) ∧
      inspect (R j.val z a) (q z) d a F = true

variable {R X}

theorem Certifies.actual (test : Certifies X R r d)
    (z a : Nat) (lo : 1 ≤ a) (hi : a ≤ q z+2) (j : Fin (Private.count r z)) :
    ∀ t ∈ histories hh S f X j.val z a,
      Catalog.Follows (catalog (R j.val z a)) (q z) d t ∧
      Common.clear (q z) (Common.all (m z)) a t = true := by
  rintro _ ⟨ω,rfl⟩
  obtain ⟨F,allow,paid⟩ := test z a lo hi j (Derived.tags ω.1)
  apply inspect_iff.mp paid
  exact allow.derived _ _ _ _ _ _

theorem Certifies.all (test : Certifies X R r d)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1)) (pos : ∀ z, 0 < L z) :
    (agenda R q d pos).All hh S f r X := by
  refine book_all hh S f X _ _ ?_ ?_
  · intro z a lo hi j
    exact Catalog.includes (fun _ mem ↦ (test.actual hh S f _ _ lo hi j _ mem).1)
      (histories_len hh S f X j.val z a (lim j.val z))
  intro z a lo hi j t hit
  exact (test.actual hh S f z a lo hi j t hit).2

theorem Certifies.enough (test : Certifies X R r d)
    (lim : ∀ j z v, Game.QueryBound (X j z v) (q z+1)) (pos : ∀ z, 0 < L z) :
    Enough hh S f X r (priceAt q L d) := by
  intro z a lo hi j
  have passed := test.actual hh S f z a lo hi j
  exact ⟨(Catalog.includes (fun _ hit ↦ (passed _ hit).1) (histories_len hh S f X _ _ _
      (lim j.val z))).compact (positive q d pos z),
    fun _ hit ↦ (passed _ hit).2⟩

theorem Certifies.raw_all {A : Original P bits m σ r}
    (test : Certifies (q := q) (fun j z _ ↦ rawPlayer q A j z) R r d) (pos : ∀ z, 0 < L z) :
    (agenda R q d pos).RawAll hh S r A :=
  test.all hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ Actor.originals_limit q (Private.fix A j) z) pos

theorem Certifies.flex_all {U : Tagged P bits m q σ r}
    (test : Certifies (flexPlayer U) R r d) (pos : ∀ z, 0 < L z) :
    (agenda R q d pos).FlexAll hh S r U :=
  test.all hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (fun j ↦ Actor.tagged_limit (Private.fix U j)) pos

end Script.Requests
end Observe.Windows.Cross.Projection

end Proofs.BeeKEM.Security.Live.Agreement
