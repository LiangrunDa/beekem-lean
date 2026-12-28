module

public import Proofs.BeeKEM.Security.CommonIntervalClusters
public import Proofs.BeeKEM.Security.CommonIntervalAdvice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common

open MeasureTheory IdealSecret SingleChallenge Batch.Path

namespace Grid

variable {m q k d L w : Nat} {t : Transcript (User m)} {use : Access m}
    {F : Template m q L w}

abbrev rows (w d : Nat) := CoveringArray.width w d
abbrev width (L w d : Nat) := L * rows w d + 1

structure Table (w d : Nat) where
  atRow : CoveringArray.Table (Fin w) (rows w d)
  full : CoveringArray.Covers d atRow

theorem exists_table (w d : Nat) : Nonempty (Table w d) := by
  have ex := CoveringArray.exists_table (Fin w) d
  rw [Fintype.card_fin] at ex
  obtain ⟨T, ok⟩ := ex
  exact ⟨T, ok⟩

def menu (F : Template m q L w) (T : Table w d) : Menu m q (width L w d) where
  mask := Fin.cases (Interval.blank m q) fun r ↦
    let p : Fin L × Fin (rows w d) := finProdFinEquiv.symm r
    F.build p.1 (T.atRow p.2)
  fallback := 0

theorem entry (F : Template m q L w) (T : Table w d) (j : Fin L) (r : Fin (rows w d)) :
    (menu F T).mask (finProdFinEquiv (j, r)).succ = F.build j (T.atRow r) := by
  simp only [menu, Fin.cases_succ, Equiv.symm_apply_apply]

def Fits (F : Template m q L w) (d : Nat) (k : Nat) (use : Access m)
    (t : Transcript (User m)) : Prop :=
  (∃ i : Slot q, Targets use t.log i) → F.Supports k use t d

theorem Fits.chosen (fit : Fits F d k use t) (T : Table w d) :
    (menu F T).chosen k use t = true := by
  rw [Menu.chosen_iff]
  by_cases live : ∃ i : Slot q, Targets use t.log i
  · obtain ⟨j, s, v, few, valid⟩ := fit live
    obtain ⟨r, agree⟩ := T.full s few v
    exact ⟨_, (entry F T j r).symm ▸ valid _ agree⟩
  exact ⟨0, Interval.valid_of_empty live⟩

theorem Fits.of_dense {a : Nat} (wired : F.Wired) (ok : ¬ Sample.scarce F.menu k use t a) :
    Fits F (Pins.pinBudget a) k use t :=
  fun _ ↦ wired.supports ok

theorem fixed_table (L w d : Nat) :
    ∃ T : Table w d, ∀ {m q} (F : Template m q L w) k use t,
      Fits F d k use t → (menu F T).chosen k use t = true := by
  obtain ⟨T⟩ := exists_table w d
  exact ⟨T, fun _ _ _ _ fit ↦ fit.chosen T⟩

end Grid

namespace Grouping

variable {m q k d : Nat} {t : Transcript (User m)} {use : Access m}
    {key : Labels q}

def allUsers (m : Nat) (key : Labels q) := single (fun _ : User m ↦ true) key

theorem Covers.fits (cover : Covers key use t d)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Grid.Fits (allUsers m key) d k use t := by
  rintro ⟨i, hit⟩
  obtain ⟨on, off, branches, few, recv⟩ := cover ⟨i, hit⟩
  exact ⟨0, works_iff.mpr ⟨_, _, few, branches.received log safe hit recv⟩⟩

theorem Covers.chosen (cover : Covers key use t d)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) (T : Grid.Table (q+1) d) :
    (Grid.menu (allUsers m key) T).chosen k use t = true :=
  (cover.fits log safe).chosen T

theorem universal (m q d : Nat) (key : Labels q) :
    ∃ C : Menu m q (2^d*(2*(q+1)+1)+1), ∀ k use t,
      Timing.Actual t.dag t.log → BeePred t.dag k t.log →
      Covers key use t d → C.chosen k use t = true := by
  rw [← Nat.one_mul (2^d*(2*(q+1)+1))]
  obtain ⟨T⟩ := Grid.exists_table (q+1) d
  exact ⟨Grid.menu (allUsers m key) T, fun _ _ _ log safe cover ↦ cover.chosen log safe T⟩

end Grouping

end Proofs.BeeKEM.Security.Live.Wide.Select.Common
