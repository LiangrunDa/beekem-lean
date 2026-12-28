module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesProject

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

theorem cost_eq (ok : (D).Valid (P₀)) (permit : permits (D) c A) (order : l ≤ v) :
    cost hh k i t c A l v =
      (changes (crop l v c) (project hh k i t c A l v) (T₀)).card := by
  rw [← card_toLeft_add_card_toRight,project_left ok permit,project_right ok permit order,
    card_union_of_disjoint, cost]
  apply disjoint_left.mpr
  intro j high low
  have lower := (TracePlan.least_required hh ok (Replay.Mixed.deep i c).ge).2 j
  have upper := (ceiling_upper (M := P₀) ok (Replay.Mixed.cap i c) permit.1).2 j
  exact ((mem_filter.mp high).2.trans_le (lower.trans upper)).not_ge
    ((mem_filter.mp low).2.le.trans order)

theorem minimal (ok : (D).Valid (P₀)) (order : l ≤ v) (good : Good (D) i M) :
    ∃ A, permits (D) c A ∧ cost hh k i t c A l v ≤ (changes (crop l v c) M (T₀)).card := by
  let A : User m → Bool := fun x ↦ c.1 x || M.initial x
  have allowed : permits (D) c A :=
    ⟨fun _ on ↦ Bool.or_eq_true_iff.mpr (.inl on), fun x on ↦
      (Bool.or_eq_true_iff.mp on).elim (ok.1 x) (good.1.1 x)⟩
  refine ⟨A,allowed,?_⟩
  rw [cost_eq ok allowed order,← card_toLeft_add_card_toRight,
    ← card_toLeft_add_card_toRight,
    project_left ok allowed,project_right ok allowed order]
  apply Nat.add_le_add <;> apply card_le_card
  · intro x mem
    obtain ⟨seen,off⟩ := mem_filter.mp mem
    refine mem_toLeft.mpr (mem_filter.mpr ⟨mem_toLeft.mp seen,?_⟩)
    change (M.initial x).toNat ≠ (c.1 x).toNat
    simp only [A] at off
    cases hl : c.1 x <;> cases hr : M.initial x <;> simp [hl,hr] at off ⊢
  intro j mem
  have low := (TracePlan.least_required hh good.1 good.2.1.ge).2 j
  have high := (ceiling_upper (A := A) good.1 good.2.2
    (fun _ on ↦ Bool.or_eq_true_iff.mpr (.inr on))).2 j
  rw [mem_toRight,changes,mem_filter,level,want,crop_val]
  rcases mem_union.mp mem with left | right
  · obtain ⟨seen,up⟩ := mem_filter.mp left
    exact ⟨mem_toRight.mp seen,by omega⟩
  obtain ⟨seen,down⟩ := mem_filter.mp right
  exact ⟨mem_toRight.mp seen,by omega⟩

theorem crop_iff (run : Replay.RealLog q hh k t) (ok : (D).Valid (P₀)) (order : l ≤ v) :
    Serves k R i (crop l v c) t ↔ ∃ A, permits (D) c A ∧ cost hh k i t c A l v ≤ R := by
  constructor
  · rintro ⟨M,good,le⟩
    obtain ⟨A,yes,low⟩ := minimal ok order good
    exact ⟨A,yes,low.trans le⟩
  rintro ⟨A,yes,low⟩
  exact ⟨_,project_good run ok yes l v,(cost_eq ok yes order).symm.le.trans low⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
