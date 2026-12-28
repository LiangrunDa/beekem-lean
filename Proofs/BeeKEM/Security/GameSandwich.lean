module

public import Proofs.BeeKEM.Security.Family

@[expose] public section

namespace Proofs.BeeKEM.Security.Game

open MeasureTheory
open scoped ENNReal

variable {U Ω S R : Type} (G : Game U Ω S R) (A : Player U R)
    (B : Bool → Player U R) (k : Nat) (E : Set Ω)

def Scored (b : Bool) (x : Ω) := Accept k true (G.run A k (fun _ ↦ b) x)

structure Sandwich : Prop where
  lower : ∀ x, G.Scored (B false) k true x → G.Scored A k true x
  upper : ∀ x, G.Scored A k true x → G.Scored (B true) k true x
  ideal : ∀ b x, x ∉ E → (G.Scored (B b) k false x ↔ G.Scored A k false x)

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G A B k E}

theorem Sandwich.ki (sand : G.Sandwich A B k E) :
    G.ki μ A k ≤ max (G.ki μ (B false) k) (G.ki μ (B true) k) + μ.real E := by
  let p := fun (a : Player U R) (b : Bool) ↦ μ.real {x | G.Scored a k b x}
  have lo : p (B false) true ≤ p A true := measureReal_mono fun x ↦ sand.lower x
  have hi : p A true ≤ p (B true) true := measureReal_mono fun x ↦ sand.upper x
  have lo' : p A false ≤ p (B false) false + μ.real E := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ E)
    intro x hit
    exact or_iff_not_imp_right.mpr fun h ↦ (sand.ideal false x h).mpr hit
  have hi' : p (B true) false ≤ p A false + μ.real E := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ E)
    intro x hit
    exact or_iff_not_imp_right.mpr fun h ↦ (sand.ideal true x h).mp hit
  change |p A true - p A false| ≤
    max |p (B false) true - p (B false) false| |p (B true) true - p (B true) false| + μ.real E
  apply abs_sub_le_iff.mpr
  constructor
  · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    linarith only [hi,hi',le_abs_self (p (B true) true - p (B true) false)]
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    linarith only [lo,lo',neg_le_abs (p (B false) true - p (B false) false)]

theorem Sandwich.bound (sand : G.Sandwich A B k E) :
    ENNReal.ofReal (G.ki μ A k) ≤
      ENNReal.ofReal (G.ki μ (B false) k) + ENNReal.ofReal (G.ki μ (B true) k) + μ E := by
  refine (ENNReal.ofReal_le_ofReal (sand.ki μ)).trans ?_
  rw [ENNReal.ofReal_add (Game.ki_nonneg.trans (le_max_left _ _)) measureReal_nonneg,
    ofReal_measureReal]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal
    (max_le (le_add_of_nonneg_right Game.ki_nonneg) (le_add_of_nonneg_left Game.ki_nonneg))
    |>.trans ENNReal.ofReal_add_le) _

end Proofs.BeeKEM.Security.Game
