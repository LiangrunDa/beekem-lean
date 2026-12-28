module

public import Proofs.BeeKEM.Security.PhaseLearningRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

variable {m q k : Nat} {M : Mask m q} {t : Transcript (User m)}

def least (q : Nat) (t : Transcript (User m)) : Mask m q where
  initial x := (List.finRange (q+1)).any fun i ↦
    target (Common.all m) t.log i && (rosterLeast t.dag t.log i).initial x
  row j := (List.finRange (q+1)).any fun i ↦
    target (Common.all m) t.log i && (rosterLeast t.dag t.log i).row j

abbrev Needed (t : Transcript (User m)) (i : Wide.Slot q) :=
  Targets (Common.all m) t.log i

theorem initial_iff {x : User m} :
    (least q t).initial x = true ↔
      ∃ i : Wide.Slot q, Needed t i ∧ (rosterLeast t.dag t.log i).initial x = true := by
  simp only [least,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,target_iff,Needed]

theorem row_iff {j : Wide.Slot q} :
    (least q t).row j = true ↔
      ∃ i : Wide.Slot q, Needed t i ∧ (rosterLeast t.dag t.log i).row j = true := by
  simp only [least,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,target_iff,Needed]

theorem active {i : Wide.Slot q} (need : Needed t i) : (least q t).row i = true :=
  row_iff.mpr ⟨i,need,rosterLeast_active ..⟩

theorem closed (q : Nat) (t : Transcript (User m)) :
    (least q t).Rostered t.dag t.log := by
  intro j h
  obtain ⟨i,w,a⟩ := row_iff.mp h
  obtain ⟨leaf,row⟩ := rosterLeast_rostered t.dag t.log i j a
  exact ⟨fun b hb ↦ initial_iff.mpr ⟨i,w,leaf b hb⟩,
    fun s hs ↦ row_iff.mpr ⟨i,w,row s hs⟩⟩

theorem minimal (ok : ValidMask (Common.all m) k t M) :
    (∀ x, (least q t).initial x = true → M.initial x = true) ∧
    (∀ i, (least q t).row i = true → M.row i = true) := by
  constructor
  · intro x yes
    obtain ⟨i,r,w⟩ := initial_iff.mp yes
    exact (rosterLeast_subset ok.2.1 (ok.1 i r)).1 _ w
  · intro j yes
    obtain ⟨i,r,w⟩ := row_iff.mp yes
    exact (rosterLeast_subset ok.2.1 (ok.1 i r)).2 _ w

def Possible (q k : Nat) (t : Transcript (User m)) : Prop :=
  ∃ M : Mask m q, ValidMask (Common.all m) k t M

theorem least_valid : ValidMask (Common.all m) k t (least q t) ↔ Possible q k t := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,?_⟩
  rintro ⟨_,ok⟩
  exact ⟨fun _ ↦ active,closed q t,ok.2.2.down (minimal ok).1 (minimal ok).2⟩

theorem possible_iff :
    Possible q k t ↔ ∀ i : Wide.Slot q, Needed t i →
      (rosterLeast t.dag t.log i).OutsideWallet t.log k := by
  constructor
  · rintro ⟨_,ok⟩ i need
    exact rosterLeast_wallet ok.2.1 (ok.1 i need) ok.2.2
  intro ok
  refine least_valid.mp ⟨fun _ ↦ active,closed q t,?_⟩
  intro x s leak
  constructor
  · intro sel
    obtain ⟨i,r,w⟩ := initial_iff.mp sel
    exact (ok i r x s leak).1 w
  · intro j sel
    obtain ⟨i,r,w⟩ := row_iff.mp sel
    exact (ok i r x s leak).2 _ w

def possible (q k : Nat) (t : Transcript (User m)) : Bool :=
  Scan.outsideWallet (least q t) t.log k

theorem possible_eq : possible q k t = true ↔ Possible q k t := by
  rw [possible,Scan.outsideWallet_iff,← least_valid]
  exact ⟨fun ok ↦ ⟨fun _ ↦ active,closed q t,ok⟩,fun ok ↦ ok.2.2⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning
