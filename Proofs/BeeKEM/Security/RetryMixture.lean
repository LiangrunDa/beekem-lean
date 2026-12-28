module

public import Proofs.BeeKEM.Security.RetryCompare
public import Proofs.BeeKEM.Security.LotteryFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M u a r w : Nat}

variable (C : Menu m q L) (k : Nat) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

theorem qualified (A : Player P n m) (x : Draw P m q h)
    (limit : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Residual.Qualified (C.byWallet k) (screen C k) hh K e f A k x := by
  intro i j y R yes hit
  have got := C.coveredWallet ((screen_iff _ _ _).mp hit i yes.1)
  dsimp only at got
  rw [yes.2] at got
  have src := sources_of_roster R hh K e f k x y _ A limit room got.1
  exact ⟨passed_of_sources R hh K e f k x y _ A limit room src,
    listed_of_wallet R hh K e f k x y _ A limit got.2⟩

abbrev Menus (m q u L : Nat) := Fin u → Menu m q L

def plan (J : Menus m q u L) (k : Nat) (r : Fin (u*L)) : Plan m q (L+1) :=
  let menu := J (finProdFinEquiv.symm r).1
  Residual.splitPlan (menu.byWallet k) (screen menu k)

def place (r : Fin (u*L)) : Fin (L+1) := (finProdFinEquiv.symm r).2.succ

theorem average (pos : 0 < u) (a : ℝ) (g : Fin u → ℝ) (p : Slot q → Fin (u*L) → ℝ)
    (eq : ∀ s, a = g s + ∑ i, ∑ j, p i (finProdFinEquiv (s,j))) :
    (u : ℝ) * (a - mean g) = ∑ i, ∑ r, p i r := by
  have hu : (u : ℝ) ≠ 0 := by positivity
  rw [mean, mul_sub, mul_div_cancel₀ _ hu]
  have start : (u : ℝ) * a = ∑ s, (g s + ∑ i, ∑ j, p i (finProdFinEquiv (s,j))) := by
    simp_rw [← eq]
    simp
  rw [start, Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fintype.sum_prod_type (f := fun x ↦ p i (finProdFinEquiv x))]
  exact Equiv.sum_comp finProdFinEquiv (p i)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem covered (S : Sources P Unit) (A : Derived.Tagged P n m q)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Residual.Covered (C.byWallet k) (screen C k) hh K e f S A k :=
  ae_of_all _ fun x ↦ qualified C k hh K e f _ x (limit _) room

noncomputable def residual (J : Menus m q u L) (k : Nat) (hh : 0 < h) (K : Keys P)
    (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    (A : Derived.Tagged P n m q) : ℝ :=
  mean (fun s ↦ Residual.gap (screen (J s) k) hh K e f S A k)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
