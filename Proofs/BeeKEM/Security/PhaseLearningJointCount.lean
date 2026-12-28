module

public import Proofs.BeeKEM.Security.PhaseLearningJointOmit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k n : Nat}
open Teach.Closure (selectMask data model fitsSample)

open Teach.Closure (Reason marked_iff)

def Eligible (k : Nat) (pool : Set (Trace m)) (v : Pair m) : Prop :=
  ∀ b, Game.Accept k true (v b) → v b ∈ pool

def CheckedFit (C : Teach.Plan m q B W) (k : Nat) (pool : Set (Trace m))
    (Y : Fin t → Pair m) (v : Pair m) : Prop :=
  (∀ j, Eligible k pool (Y j)) → Eligible k pool v → fitsPair C k Y v

def Small (C : Teach.Plan m q B W) (k : Nat) (pool : Set (Trace m)) (L : Nat) : Prop :=
  ∀ n, ∀ Y : Fin n → Pair m, (∀ j, Eligible k pool (Y j)) →
    ∃ key : Fin L → Location m q B,
      ∀ l, (data C (combine k Y)).Marked l → ∃ r, key r = l

variable {C : Teach.Plan m q B W} {x : Fin (t+1) → Pair m} {pool : Set (Trace m)} {L : Nat}

theorem count {L : Nat} (key : Fin L → Location m q B)
    (listed : ∀ l, (data C (combine k x)).Marked l → ∃ r, key r = l)
    (s : Finset (Fin (t+1))) (miss : ∀ i ∈ s, ¬ fitsPair C k (omitAt i x) (x i)) :
    s.card ≤ L := by
  have choose_key (a : s) : ∃ r, (data C (combine k x)).Marked (key r) ∧
      ∀ j, Reason (data C (combine k x)) j (key r) → source j = a.val := by
    obtain ⟨l,on,why⟩ := unique_reason (miss a a.property)
    obtain ⟨r,rfl⟩ := listed l on
    exact ⟨r,on,why⟩
  choose code ok using choose_key
  have inj : Function.Injective code := by
    intro a b eq
    obtain ⟨j,jh⟩ := marked_iff.mp (ok a).1
    have ah := (ok a).2 j jh
    rw [eq] at jh
    exact Subtype.ext (ah.symm.trans ((ok b).2 j jh))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem Small.limit (size : Small C k pool L) (t : Nat) :
    Limit Set.univ (CheckedFit (t := t) C k pool) L := by
  intro x s miss
  by_cases good : ∀ j, Eligible k pool (x j)
  · obtain ⟨key,list⟩ := size _ x good
    exact count key list s fun i hi hit ↦ (miss i hi).2 fun _ _ ↦ hit
  have empty : s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    refine (miss i hi).2 fun tail head ↦ False.elim (good ?_)
    intro j
    by_cases eq : j = i
    · exact eq.symm ▸ head
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq eq
    exact tail b
  simp [empty]

theorem small_full (C : Teach.Plan m q B W) (k : Nat) (pool : Set (Trace m)) :
    Small C k pool (Teach.capacity m q B W) := by
  intro t x _
  have size : Fintype.card (Labeling.Index m q B W) = Teach.capacity m q B W := by
    simp [Labeling.Index,Teach.capacity,User,Wide.Slot,Nat.mul_add]
  let e := Fintype.equivFinOfCardEq size
  let keys := Labeling.locations (Feature.book m q B W)
  refine ⟨keys ∘ e.symm,?_⟩
  intro l h
  obtain ⟨j,eq⟩ := (C.field.listed (combine k x) (C.group ∘ combine k x) (Common.all m)).complete l h
  exact ⟨e j,by rw [Function.comp_apply,Equiv.symm_apply_apply]; exact eq⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
