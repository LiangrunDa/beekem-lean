module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalCurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Policy

def charge (n u : Nat) := n.choose (min u (n/2))

theorem charge_le {e u n : Nat} (le : e ≤ u) : n.choose e ≤ charge n u := by
  unfold charge
  rcases le_total (n/2) u with big|small
  · rw [min_eq_right big]
    exact Nat.choose_le_middle e n
  rw [min_eq_left small]
  induction le using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ d lt ih =>
    exact (Nat.choose_le_succ_of_lt_half_left (lt_of_lt_of_le lt small)).trans ih

theorem charge_iff {n u L : Nat} :
    charge n u ≤ L ↔ ∀ e ≤ u, n.choose e ≤ L :=
  ⟨fun ok _ le ↦ (charge_le le).trans ok,fun all ↦ all _ (min_le_left ..)⟩

def Affordable (n u r L : Nat) : Prop := u ≤ r ∨ charge n u ≤ L

theorem Affordable.mono {n r u v : Nat} (ok : Affordable n u r L) (le : v ≤ u) :
    Affordable n v r L :=
  ok.imp (le.trans ·) (fun small ↦ charge_iff.mpr fun _ he ↦ charge_iff.mp small _ (he.trans le))

theorem Affordable.close {n r u e : Nat} (ok : Affordable n u r L) (le : e ≤ u) :
    min e (n-e) ≤ r ∨ Cuts.Size.weight e (n-e) ≤ Nat.log 2 L := by
  rcases ok with fixed|small
  · exact .inl ((min_le_left ..).trans (le.trans fixed))
  rcases le_or_gt e n with low|high
  · have pow := (Cuts.Size.weigh e (n-e)).1
    rw [Nat.add_sub_of_le low] at pow
    exact .inr (Nat.le_log_of_pow_le (by decide) (pow.trans ((charge_le le).trans small)))
  exact .inl (by omega)

end Policy

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
