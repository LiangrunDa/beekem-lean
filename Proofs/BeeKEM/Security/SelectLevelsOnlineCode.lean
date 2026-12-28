module

public import Proofs.BeeKEM.Security.SelectLevelsExposureFee

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

structure Code (F : Mask m q) (h : Nat) where
  height : Slot q → Fin (h+1)
  active : ∀ j, 0 < (height j).val ↔ F.row j = true

namespace Code

variable {c d : Code F h}

theorem ext (eq : ∀ j, (c.height j).val = (d.height j).val) : c = d := by
  have e := funext fun j ↦ Fin.ext (eq j)
  cases c
  cases d
  congr

noncomputable instance : Fintype (Code F h) :=
  Fintype.ofInjective height fun _ _ eq ↦ ext fun j ↦ congrArg Fin.val (congrFun eq j)

instance : DecidableEq (Code F h) := fun c d ↦
  decidable_of_iff (c.height = d.height)
    ⟨fun e ↦ ext fun j ↦ congrArg Fin.val (congrFun e j),congrArg height⟩

def profile (c : Code F h) : Profile m q := ⟨F.initial,fun j ↦ (c.height j).val⟩

theorem bound (c : Code F h) (j : Slot q) : c.profile.keep j ≤ h :=
  Nat.lt_succ_iff.mp (c.height j).isLt

theorem leaves (c : Code F h) : c.profile.leaves = F := by
  have rows : (fun j ↦ decide (0 < c.profile.keep j)) = F.row := by
    funext j
    exact Bool.eq_iff_iff.mpr ((iff_of_eq decide_eq_true_eq).trans (c.active j))
  unfold Profile.leaves
  rw [rows]
  rfl

def seed (F : Mask m q) (hh : 0 < h) : Code F h where
  height j := if F.row j then ⟨1,Nat.succ_lt_succ hh⟩ else 0
  active j := by cases F.row j <;> simp

end Code

def fixed (F : Mask m q) (E : Evidence m q h) : Evidence m q h :=
  ⟨F.initial,F.row,E.inputs⟩

def choose (F : Mask m q) (hh : 0 < h) (E : Evidence m q h) : Code F h where
  height j := ⟨(fixed F E).optimal.keep j,Nat.lt_succ_of_le ((fixed F E).optimal_le j)⟩
  active _ := Exposure.row_positive hh

theorem profile_choose (F : Mask m q) (hh : 0 < h) (E : Evidence m q h) :
    (choose F hh E).profile = (fixed F E).optimal := by
  have e : (fixed F E).optimal.initial = F.initial :=
    ((fixed F E).fill_partial le_rfl).init
  change Profile.mk F.initial (fixed F E).optimal.keep = _
  exact congrArg (fun f ↦ Profile.mk f (fixed F E).optimal.keep) e.symm

def pick (F : Mask m q) (hh : 0 < h) (t : Transcript (User m)) : Code F h :=
  choose F hh (Evidence.byLog q h 0 t)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
