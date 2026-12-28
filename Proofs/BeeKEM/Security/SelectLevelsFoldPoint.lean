module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineCompute
public import Proofs.BeeKEM.Security.SelectLevelsRawRate
public import Proofs.BeeKEM.Security.SelectLevelsRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Fold

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

theorem paired_iff (a b c d : Bool) :
    Public.Layer.Paired a b c d ↔ bit a + bit d = bit b + bit c := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [Public.Layer.Paired,bit]

variable (test : Transcript (User m) → Bool) (hh : 0 < h) (i : Slot q)

def score (c : Code F h) (t : Transcript (User m)) :=
  decide (c.profile.keep i = h) && decide (pick F hh t = c) && test t

theorem score_iff (c : Code F h) (t : Transcript (User m)) :
    score test hh i c t = true ↔
      c.profile.keep i = h ∧ pick F hh t = c ∧ test t = true := by
  simp only [score,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

variable (F : Mask m q) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (pad : Bits n) (j : Slot q) (b : Bool) (depth : Nat)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h)
    (aux : P.PK) (B : Player P n m) (vs : Fin h → Version P) (d : Fin h → Bits n)

theorem output_sum :
    bit (output F depth test hh g fill k pad i j b pool w aux B vs d) =
      ∑ c : Code F h, if c.profile.keep j = depth then
        bit (observe c.profile (score test hh i c) hh g fill k pad i j b pool w aux B vs d)
        else 0 := by
  let R := trial (F := F) hh g fill k pad i j b pool w aux B vs d
  let f (c : Code F h) := bit (accepts h depth i j c.profile && test (R c))
  have eq := (causal hh g fill k pad i j b pool w aux B vs d F).sum hh f
  refine eq.symm.trans (Finset.sum_congr rfl ?_)
  intro c _
  change (if pick F hh (R c) = c then f c else 0) =
    if c.profile.keep j = depth then bit (score test hh i c (R c)) else 0
  by_cases same : pick F hh (R c) = c <;> by_cases cut : c.profile.keep j = depth <;>
    simp [f,bit,score,accepts,same,cut]

end Fold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
