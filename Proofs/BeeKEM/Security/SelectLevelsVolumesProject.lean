module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesCeiling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense Serves)
open Histograms (Group Shape shape act symmetric orbit representative)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {a b r k B R L W : Nat} {c : Seed m q h}

open Levels.Retention (meet asProfile level want)
open RowBox (changes)
open TracePlan (Contains)

variable {E : Evidence m q h} {A : User m → Bool} {M N : Profile m q}
    {l v : Fin (h+1)}

local notation "M₀" => required hh i t
local notation "D" => Evidence.byLog q h k t
local notation "T₀" => touched i t.log
local notation "P₀" => encode i c
local notation "N₀" => ceiling (D) A

def project (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (c : Seed m q h) (A : User m → Bool) (l v : Fin (h+1)) :=
  (required hh i t).merge ((meet (encode i c) (asProfile (Strata.flat m q v))).merge
    (meet (ceiling (Evidence.byLog q h k t) A) (asProfile (Strata.flat m q l))))

theorem project_keep (l v : Fin (h+1)) (hh : 0 < h) (k : Nat) (i j : Slot q)
    (t : Transcript (User m)) (c : Seed m q h) (A : User m → Bool) :
    (project hh k i t c A l v).keep j =
      max ((required hh i t).keep j) (max (min ((encode i c).keep j) v.val)
        (min ((ceiling (Evidence.byLog q h k t) A).keep j) l.val)) := rfl

theorem project_good (run : Replay.RealLog q hh k t) (ok : (D).Valid (P₀))
    (permit : permits (D) c A) (l v : Fin (h+1)) :
    Good (D) i (project hh k i t c A l v) := by
  have good := Retention.mandatory hh (TracePlan.full_of_valid ok (Replay.Mixed.deep i c).ge)
  have left := Retention.valid_meet_zero ok ((Strata.flat_graded m q v).valid run)
    (Replay.Mixed.cap i c)
  have right := Retention.valid_meet_zero (ceiling_valid permit.2)
    ((Strata.flat_graded m q l).valid run) (ceiling_cap _ _)
  refine ⟨Retention.valid_merge good.1 (Retention.valid_merge left right),?_,?_⟩
  · rw [project_keep,good.2.1]
    omega
  intro j
  rw [project_keep]
  exact max_le (good.2.2 j) (max_le ((min_le_right _ _).trans (Nat.le_of_lt_succ v.isLt))
    ((min_le_right _ _).trans (Nat.le_of_lt_succ l.isLt)))

theorem project_left (ok : (D).Valid (P₀)) (permit : permits (D) c A)
    (l v : Fin (h+1)) :
    (changes (crop l v c) (project hh k i t c A l v) (T₀)).toLeft = added i t c A := by
  ext x
  have inc : (M₀).initial x = true → c.1 x = true :=
    (TracePlan.least_required hh ok (Replay.Mixed.deep i c).ge).1 x
  have more := permit.1 x
  simp only [changes,mem_toLeft,mem_filter,level,want,added,crop,project,
    Profile.merge,meet,asProfile,Strata.flat,ceiling_left,encode]
  cases h₀ : (M₀).initial x <;> cases h₁ : c.1 x <;> cases h₂ : A x <;>
    simp [h₀,h₁,h₂] at inc more ⊢

theorem project_right (ok : (D).Valid (P₀)) (permit : permits (D) c A)
    (order : l ≤ v) :
    (changes (crop l v c) (project hh k i t c A l v) (T₀)).toRight =
      Strata.above hh i t v.val ∪ short (D) A i t l.val := by
  ext j
  simp only [changes,mem_toRight,mem_filter,mem_union,level,want,project_keep,crop_val,
    Strata.above,Lineage.higher,short,← and_or_left]
  apply and_congr_right
  intro mem
  have lower := (TracePlan.least_required hh ok (Replay.Mixed.deep i c).ge).2 j
  have upper := (ceiling_upper (M := P₀) ok (Replay.Mixed.cap i c) permit.1).2 j
  have eq := (Density.encode_own i t c).2 j (mem_toRight.mpr mem)
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
