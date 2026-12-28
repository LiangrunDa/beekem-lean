module

public import Proofs.BeeKEM.Security.PhaseLearningColorPruneMenu
public import Proofs.BeeKEM.Security.PhaseLearningPruneSupported

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount)
open Joint (Palettes)

namespace Direct

variable {P : Nat → Suite} {bits m q h N B W : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {J : Cuts q N} {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W} {D : Palettes bits m q N B}

def Checked (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W)
    (D : Palettes bits m q N B) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, Points (F z k u) (D z k u) k
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

theorem Checked.full (ok : Checked J hh K e f A F D) : Full J hh K e f A F B :=
  fun z k hk u ↦ (ok z k hk u).feasible

theorem full_iff (pos : ∀ z, 0 < B z) :
    Full J hh K e f A F B ↔ ∃ D : Palettes bits m q N B, Checked J hh K e f A F D := by
  refine ⟨?_,fun ⟨_,ok⟩ ↦ ok.full⟩
  intro ok
  have choices (z k : Nat) (u : Seeds bits q N z) :
      ∃ rules : Fin (B z) → Site (m z) (q z) → Bool,
        1 ≤ k → Points (F z k u) (Palette.scan (pos z) rules) k
          (Joint.scored k (Joint.outputs J hh K e f A z k u)) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨rules,good⟩ := (feasible_scan (pos z)).mp (ok z k hk u)
      exact ⟨rules,fun _ ↦ good⟩
    exact ⟨fun _ _ ↦ false,fun yes ↦ (hk yes).elim⟩
  choose rules cert using choices
  exact ⟨fun z k u ↦ Palette.scan (pos z) (rules z k u),fun z k hk u ↦ cert z k u hk⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit} {err : Amount}

def Tolerates (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W)
    (D : Palettes bits m q N B) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Points (F z k u) (D z k u) k pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

theorem Checked.tolerates (ok : Checked J hh K e f A F D) :
    Tolerates J hh K e S f A F D (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  rw [mean_const ((J z).nonempty (bits z))]

theorem Tolerates.supported (ok : Tolerates J hh K e S f A F D err) :
    Supported J hh K e S f A F B err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨pool,task.feasible,rare⟩

theorem Tolerates.attains (ok : Tolerates J hh K e S f A F D err)
    (pos : ∀ z, 0 < B z) (d : Nat) :
    Attains J hh K e S f A (plans F D pos) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,task.ready (pos z),rare⟩

theorem Checked.attains (ok : Checked J hh K e f A F D) (pos : ∀ z, 0 < B z) (d : Nat) :
    Attains J hh K e S f A (plans F D pos) d (fun _ _ ↦ 0) :=
  ok.tolerates.attains pos d

end Direct

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
