module

public import Proofs.BeeKEM.Security.SelectLevelsShareMerge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}
variable {G : Grouping m q} {u : Spot.Test m q} {F : Spot.Score m}

open Finset

def taken (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (R : Nat → Nat) :
    PublicEvent m := fun z k ↦ portion p W d (R z) z k

def rest (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (R : Nat → Nat) :
    PublicEvent m := fun z k t ↦ p z k t ∧ tail W d R z k t

theorem apart (h : rest W d p R z k t) : ¬taken W d p R z k t :=
  fun inside ↦ h.2.2 inside.1.2

theorem split (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (R : Nat → Nat) :
    Spot.portion d p = fun z k t ↦ taken W d p R z k t ∨ rest W d p R z k t := by
  funext z k t
  apply propext
  constructor
  · intro h
    by_cases yes : History.common W (tag W d) (R z) z k t
    · exact .inl ⟨⟨h.1,yes⟩,h.2⟩
    exact .inr ⟨h.2,h.1,yes⟩
  exact fun h ↦ h.elim (fun a ↦ ⟨a.1.1,a.2⟩) fun a ↦ ⟨a.2.1,a.1⟩

theorem diffuse_rest (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (rise : Growing R) : Diffuse W d (rest W d p R) :=
  (diffuse_tail W d rise).sub fun _ _ _ h ↦ h.2

theorem Controlled.slow (ok : Controlled W d p G F) :
    Slowly fun R ↦ WindowSmall q (total W d (taken W d p R) G F) := by
  let f := fun b z k ↦ magnitude (total W d (portion p W d b) G F) z (clipped q z k)
  have bound : ∀ b, UniformSmall (f b) := fun b ↦ (window_iff q _).mpr (ok b)
  obtain ⟨U,rise,small⟩ := slow_limit
    (fun n z k ↦ ∑ b ∈ range (n+1), f b z k)
    (fun n ↦ small_sum (f := f) _ fun b _ ↦ bound b)
  refine ⟨U,rise,fun R _ le ↦ (window_iff q _).mp (small.mono fun z k _ ↦ ?_)⟩
  exact single_le_sum (f := fun b ↦ f b z k) (fun _ _ ↦ bot_le)
    (mem_range.mpr (Nat.lt_succ_of_le (le z)))

theorem Controlled.cut (ok : Controlled W d p G F) :
    ∃ R, Growing R ∧ UniformSmall (agreement W d (rest W d p R)) ∧
      WindowSmall q (total W d (taken W d p R) G F) := by
  obtain ⟨U,rise,small⟩ := ok.slow
  have yes := diffuse_rest W d p rise
  exact ⟨U,rise,(diffuse_iff yes.1).mp yes,small U rise (fun _ ↦ le_rfl)⟩

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
