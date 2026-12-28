module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

variable {M N : Profile m q} {a b : Nat} {E D : Evidence m q h}

structure Agree (a : Nat) (M N : Profile m q) : Prop where
  init : M.initial = N.initial
  keep : ∀ j : Slot q, j.val < a → M.keep j = N.keep j

namespace Agree

theorem symm (e : Agree a M N) : Agree a N M :=
  ⟨e.init.symm,fun j lt ↦ (e.keep j lt).symm⟩

theorem restrict (e : Agree a M N) (le : b ≤ a) : Agree b M N :=
  ⟨e.init,fun j lt ↦ e.keep j (lt.trans_le le)⟩

theorem stronger (e : Agree a M N) : Evidence.Stronger h a M N := by
  refine ⟨fun x ↦ by rw [e.init]; exact id,?_⟩
  intro j lt
  rw [e.keep j lt]
  exact min_le_left _ _

theorem marks (e : Agree a M N) (le : i.val ≤ a)
    {c : Address m q h} (past : old i c) : M.mark c = N.mark c :=
  Bool.eq_iff_iff.mpr ⟨e.symm.stronger.mark le past,e.stronger.mark le past⟩

theorem height_le (e : Agree a (fixed F E).optimal (fixed F D).optimal)
    (le : i.val ≤ a) (eq : E.inputs i = D.inputs i) :
    (fixed F E).optimal.keep i ≤ (fixed F D).optimal.keep i := by
  conv_rhs => rw [Evidence.optimal_eq]
  apply Evidence.le_limit _ ((fixed F E).optimal_le i)
  have ok := ((fixed F E).optimal_valid.2 i).mono le_rfl e.symm.stronger le
  exact ⟨ok.1,fun l ps found ↦ ok.2 l ps (by
    change (E.inputs i)[l]? = some ps
    rw [eq]
    exact found)⟩

end Agree

theorem choose_agree (F : Mask m q) (hh : 0 < h)
    (eq : ∀ i : Slot q, i.val < a → E.inputs i = D.inputs i) :
    Agree a (choose F hh E).profile (choose F hh D).profile := by
  rw [profile_choose,profile_choose]
  induction a with
  | zero =>
    have l := profile_choose F hh E
    have r := profile_choose F hh D
    rw [← l,← r]
    exact ⟨rfl,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
  | succ a ih =>
    have prev := ih fun i lt ↦ eq i (Nat.lt_succ_of_lt lt)
    refine ⟨prev.init,?_⟩
    intro i lt
    have le := Nat.le_of_lt_succ lt
    exact le_antisymm (prev.height_le le (eq i lt)) (prev.symm.height_le le (eq i lt).symm)

def Through (q h a : Nat) (t u : Transcript (User m)) : Prop :=
  ∀ i : Slot q, i.val < a →
    (Evidence.byLog q h 0 t).inputs i = (Evidence.byLog q h 0 u).inputs i

theorem pick_agree {u : Transcript (User m)} (F : Mask m q) (hh : 0 < h)
    (eq : Through q h a t u) : Agree a (pick F hh t).profile (pick F hh u).profile :=
  choose_agree F hh eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
