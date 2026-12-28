module

public import Proofs.BeeKEM.Security.SelectLevelsLeafRotate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed)
open Replay.Nearby (different edits Near pending)
open TracePlan (required Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q}
    {t : Transcript (User m)} {k R : Nat} {a : Coord m q} {b : User m}

open TracePlan (chosen mem_chosen members roster address coordinate Regular Unseen)

open Replay.Nearby (blank)

theorem empty_seed (hh : 0 < h) :
    seed hh (uniform m q false false) = blank m q h := rfl

theorem no_extra (E : Evidence m q h) (M : Profile m q) :
    extend E (uniform m q false false) M = M := by
  cases M
  simp [extend,uniform]

theorem price_count (hh : 0 < h) (top : (Evidence.byLog q h k t).optimal.keep i = h) :
    price hh k i t ≤ TracePlan.count hh i t := by
  have le := price_le (i := i) (t := t) (k := k) hh false false
  rw [← split_cost hh top,cost,empty_seed,no_extra] at le
  exact le

def Fits (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  price hh k i t ≤ R ∨
  (members i t).card ≤ R+1 ∨
  (blocked k t).card + (rotatedMembers i t).card ≤ R+1 ∨
  2 * (rotatedMembers i t).card + (others i t).card ≤ R+1

def Basic (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Regular i t ∧ Fits hh k R i t

def Covered (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t → ¬ (Profile.entire m q).OutsideWallet t.log k →
    Basic hh k R i t ∧ ¬ Unseen i t

theorem covered_of_members (hh : 0 < h) (ok : TracePlan.Covered k R i t) :
    Covered hh k R i t := by
  intro hit bad
  obtain ⟨⟨single,order,size⟩,visible⟩ := ok hit bad
  exact ⟨⟨⟨single,order⟩,.inr (.inl size)⟩,visible⟩

theorem covered_of_exposed (hh : 0 < h)
    (reg : Regular i t) (clean : ¬ Unseen i t)
    (le : (exposed t).card + (rotatedMembers i t).card ≤ R+1) :
    Covered hh k R i t :=
  fun _ _ ↦ ⟨⟨reg,.inr (.inr (.inl ((Nat.add_le_add_right
    (card_le_card (blocked_subset k t)) _).trans le)))⟩,clean⟩

theorem covered_of_rotations (hh : 0 < h)
    (reg : Regular i t) (clean : ¬ Unseen i t)
    (le : 2 * (rotatedMembers i t).card + (others i t).card ≤ R+1) :
    Covered hh k R i t :=
  fun _ _ ↦ ⟨⟨reg,.inr (.inr (.inr le))⟩,clean⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafChoice
