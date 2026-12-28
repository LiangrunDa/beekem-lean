module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerBit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack (throughRow Serial)
open Phase.LocalCycles (policy)
open Phase.Renew (chosen read)
open IdealSecret SingleChallenge

variable {m q k n c e lo hi : Nat} {i : Wide.Slot q}
    {x y t : Trace m} {u : User m} {qs ys : List (Query (User m))}

open Pack.Labeling (wallet_iff_permitted)
variable {pool : Set (Trace m)} {R L : Nat}

def region (q c : Nat) (x : Trace m) : Mask m q :=
  Relay.mask m (chosen (policy m c) x.log)

def Local (q k c : Nat) (x : Trace m) : Prop :=
  ValidMask (Common.all m) k x (region q c x)

theorem Local.visible (ok : Local q k c x) : Local q k c (Public.visible x) := ok

theorem Local.hide (hit : Captures lo hi 0 k [] x y) (ok : Local q k c x) : Local q k c y := by
  have edit : List.Forall₂ Weakens x.log y.log := by
    rw [hit.2.1]
    exact window_weakens lo hi _
  have eq : region q c x = region q c y := by
    unfold region
    exact congrArg (Relay.mask m) (funext fun _ ↦ chosen_eq edit)
  rw [Local,←eq]
  exact hit.valid.mpr (Phase.cover.of_valid lo hi ok)

theorem low_update (on : (limits (field m q) k x).low (.inr i) = true) :
    IsUpdate x.log (i.val+1) := by
  obtain ⟨j,hit,path⟩ := Common.least_row.mp (show
    (Common.least q (Common.all m) x).row i = true from on)
  rcases path.cases_tail with rfl | ⟨_,_,_,_,_,_,_,up,_⟩
  · exact hit.2
  exact ⟨_,up⟩

theorem Local.row (ok : Local q k c x)
    (on : (limits (field m q) k x).low (.inr i) = true) :
    i.val+1 ≤ c ∨ chosen (policy m 0) x.log i = true :=
  chosen_iff.mp ((Common.least_minimal ok.2.1 ok.1).2 i on)

theorem Local.high (ok : Local q k c x) (j : Coord m q)
    (on : value (region q c x) j = true) :
    (limits (field m q) k x).high j = true :=
  wallet_iff_permitted.mp ok.2.2 j on

theorem gap {a b : Nat} {j : Coord m q} (left : Local q k a x) (right : Local q k b y)
    (yes : demand (field m q) k true x y j = true) :
    ∃ i : Wide.Slot q, j = .inr i ∧ b < i.val+1 ∧ i.val+1 ≤ a ∧
      IsUpdate x.log (i.val+1) := by
  simp only [demand,↓reduceIte,clash,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at yes
  obtain ⟨⟨on,eq⟩,no⟩ := yes
  have off : value (region q b y) j ≠ true :=
    fun marked ↦ Bool.noConfusion ((right.high j marked).symm.trans no)
  cases j with
  | inl u => exact (off rfl).elim
  | inr i =>
    have late : b < i.val+1 := lt_of_not_ge fun h ↦ off (chosen_iff.mpr (.inl h))
    refine ⟨i,rfl,late,?_,low_update on⟩
    exact (left.row on).resolve_right fun recent ↦
      off (chosen_iff.mpr (.inr ((same eq).symm.trans recent)))

def Narrow (q k L R : Nat) (x : Trace m) : Prop :=
  ∃ c, L ≤ c ∧ Local q k c x ∧ ∃ S : Finset (Wide.Slot q), S.card ≤ R ∧
    ∀ i, L < i.val+1 → i.val+1 ≤ c → IsUpdate x.log (i.val+1) → i ∈ S

theorem few (all : ∀ x ∈ pool, Narrow q k L R x) : Few (field m q) k R pool := by
  intro x hx
  obtain ⟨a,_,left,S,few,bound⟩ := all x hx
  refine ⟨⟨_,left⟩,true,S.image Sum.inr,Finset.card_image_le.trans few,?_⟩
  intro y hy j hit
  obtain ⟨b,lb,right,_⟩ := all y hy
  obtain ⟨i,rfl,lo,hi,up⟩ := gap left right hit
  exact Finset.mem_image.mpr ⟨i,bound i (lt_of_le_of_lt lb lo) hi up,rfl⟩

theorem narrow_one (le : L ≤ c) (ok : Local q k c x)
    (only : ∀ e, L < e → e ≤ c → IsUpdate x.log e → e = c) :
    Narrow q k L 1 x := by
  refine ⟨c,le,ok,Finset.univ.filter fun i : Wide.Slot q ↦ i.val+1 = c,?_,?_⟩
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    exact Fin.ext (Nat.succ.inj ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm))
  exact fun i lo hi up ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,only _ lo hi up⟩

theorem Narrow.hide (hit : Captures lo hi 0 k [] x y) (ok : Narrow q k L R x) :
    Narrow q k L R y := by
  obtain ⟨a,b,left,S,size,bound⟩ := ok
  refine ⟨a,b,left.hide hit,S,size,fun i lo' hi' up ↦ bound i lo' hi' ?_⟩
  rw [hit.2.1] at up
  exact (window_update lo hi _ _).mp up

theorem Narrow.visible (ok : Narrow q k L R x) : Narrow q k L R (Public.visible x) := by
  obtain ⟨c,b,left,S,size,bound⟩ := ok
  exact ⟨c,b,left.visible,S,size,bound⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
