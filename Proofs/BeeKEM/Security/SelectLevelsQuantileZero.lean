module

public import Proofs.BeeKEM.Security.SelectLevelsQuantileEstimate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

open Replay.Mixed (encode)

theorem separate {α : Type} (i : Slot q) (p : α → Seed m q h) :
    Separate (fun u ↦ encode i (sample p u)) := by
  intro a b ne u v
  cases a <;> simp only [level,encode,sample,Function.update_of_ne ne]

theorem match_own {a : Coord m q} (c : Seed m q h) (ha : a ∈ touched i t.log) :
    level (encode i c) a = want c a := by
  cases a with
  | inl x => rfl
  | inr j => exact ((Density.encode_own i t c).2 j (mem_toRight.mpr ha)).symm

theorem valid_seed (run : Replay.RealLog q hh k t) (yes : Density.Serves k 0 i c t) :
    Good (Evidence.byLog q h k t) i (encode i c) :=
  ⟨(Density.serves_zero run).mp yes,Replay.Mixed.deep ..,Replay.Mixed.cap i c⟩

theorem from_sample (run : Replay.RealLog q hh k t) (base : w.base = 1)
    {p : Fin (w.size h) → Seed m q h}
    (yes : Dense (sample p) B k 0 i t)
    (sub : T ⊆ touched i t.log) (small : (touched i t.log \ T).card ≤ R)
    (same : ∀ a ∈ T, ∀ x, want (p x) a = want (w.seed c x) a) :
    w.Admits c (B^32) k R i t ∧ Affordable c (B^32) k R i t := by
  let D := Density.accepted (sample p)
    (Density.index (Evidence.byLog q h k t) i (touched i t.log) 0)
  have size : Fintype.card (w.Space m q h) ≤ B * D.card := yes
  have good (u) (hu : u ∈ D) :
      Good (Evidence.byLog q h k t) i (encode i (sample p u)) :=
    valid_seed run (Density.accept_iff.mp (Density.mem_accepted.mp hu))
  have eq : ∀ a ∈ T, ∀ u ∈ D, level (encode i (sample p u)) a =
      want (sample (w.seed c) u) a := by
    intro a ha u _
    rw [match_own _ (sub ha),want_sample,want_sample,same a ha]
  obtain ⟨ok,fits,cheap⟩ := estimate hh base size (separate i p) good eq
  exact ⟨⟨_,_,ok,small,fits⟩,_,_,ok,small,fits.1,cheap⟩

theorem dense_zero (run : Replay.RealLog q hh k t) (base : w.base = 1)
    (yes : Dense (sample (w.seed c)) B k 0 i t) :
    w.Admits c (B^32) k 0 i t ∧ Affordable c (B^32) k 0 i t :=
  from_sample run base yes (Subset.refl _) (by simp) (fun _ _ _ ↦ rfl)

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
