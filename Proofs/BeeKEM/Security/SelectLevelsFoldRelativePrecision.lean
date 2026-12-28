module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativeMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

variable {s : Pinned.Schedule q} {x y : Amount} {a : Nat}
    {W : Law m} {p : PublicEvent m}

def light (a : Nat) (W : Law m) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ ¬heavy a W p z k

theorem light_small (a : Nat) (W : Law m) (p : PublicEvent m) (q : Nat → Nat) :
    Accuracy a (mass q W (light a W p)) := by
  refine ⟨0,fun z _ k _ ↦ ?_⟩
  let j := clipped q z k
  by_cases yes : heavy a W p z j
  · have no : light a W p z j = fun _ ↦ False := by funext t; simp [light,yes]
    rw [mass,no,(W z j).empty,mul_zero]
    exact zero_le_one
  exact (mul_le_mul_right ((W z j).mono fun _ h ↦ h.1) _).trans (light_bound a W p z j yes)

theorem from_close (near : Residual.Close (fun z k ↦ x z (clipped q z k))
    (fun z k ↦ y z (clipped q z k))) (few : Precise s (a+1) (magnitude y)) :
    Precise s a (magnitude x) := by
  have err : Accuracy (a+1) (magnitude fun z _ ↦ x z (s.win z) - y z (s.win z)) := by
    obtain ⟨l,cap⟩ := near.accuracy (a+1)
    refine ⟨l,fun z hz _ _ ↦ ?_⟩
    have yes := cap z hz (s.win z) (s.pos z)
    simpa only [magnitude,show clipped q z (s.win z) = s.win z from min_eq_left (s.cap z)] using yes
  have low : Accuracy (a+1) (fun z _ ↦ magnitude y z (s.win z)) :=
    let ⟨l,bound⟩ := few
    ⟨l,fun z hz _ _ ↦ bound z hz⟩
  obtain ⟨l,bound⟩ := err.add low
  refine ⟨l,fun z hz ↦ le_trans (mul_le_mul_right ?_ _) (bound z hz 1 le_rfl)⟩
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le (x z (s.win z) - y z (s.win z)) (y z (s.win z))

theorem combine (g : PublicEvent m → Amount)
    (same : ∀ (u v : PublicEvent m) z k, u z k = v z k → g u z k = g v z k)
    (high : Precise s a (magnitude (g (trim (a+1) W p))))
    (low : Accuracy (a+1) (magnitude fun z k ↦ g (light (a+1) W p) z (clipped q z k))) :
    Precise s a (magnitude (g p)) := by
  obtain ⟨l,cap⟩ := high
  obtain ⟨u,tiny⟩ := low
  refine ⟨max l (max u 1),fun z hz ↦ ?_⟩
  by_cases yes : heavy (a+1) W p z (s.win z)
  · have eq := same (trim (a+1) W p) p z (s.win z)
      (by funext t; simp only [trim,yes,and_true])
    simpa only [magnitude,eq] using cap z (by omega)
  have eq := same (light (a+1) W p) p z (s.win z)
    (by funext t; simp only [light,yes,not_false_eq_true,and_true])
  have one : (1:ℝ≥0∞) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  refine (mul_le_mul_left (pow_le_pow_right₀ one (Nat.le_succ a)) _).trans ?_
  simpa only [magnitude,show clipped q z (s.win z) = s.win z from min_eq_left (s.cap z),eq]
    using tiny z (by omega) (s.win z) (s.pos z)

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
