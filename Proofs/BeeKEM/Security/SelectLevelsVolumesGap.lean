module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesAdaptive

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

open Levels.Retention.Pairing (Matching)
open Strata (apart outside)

variable {G : Finset (Slot q × Slot q)} {S : Finset (Slot q)}

def raise (N : Profile m q) (r : Nat) : Profile m q :=
  {N with keep := fun j ↦ N.keep j + r}

def gap (M N : Profile m q) (r : Nat) (j u : Slot q) :=
  N.keep u + r < M.keep j

def edges (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))
    (A : User m → Bool) (r : Nat) (G : Finset (Slot q × Slot q)) :=
  Matching (gap (required hh i t) (ceiling (Evidence.byLog q h k t) A) r)
    (touched i t.log).toRight G

theorem matching_le (width : v.val ≤ l.val+r) (g : edges hh k i t A r G) :
    (added i t c A).card + G.card ≤ cost hh k i t c A l v := by
  apply Nat.add_le_add_left
  apply g.cover
  intro j hj u hu edge
  by_cases big : v.val < (M₀).keep j
  · exact .inl (mem_filter.mpr ⟨hj,big⟩)
  change (N₀).keep u + r < (M₀).keep j at edge
  exact .inr (mem_filter.mpr ⟨hu,by omega⟩)

theorem optimum (ok : (D).Valid (P₀)) (permit : permits (D) c A) (r : Nat) :
    ∃ l v : Fin (h+1), ∃ G, l ≤ v ∧ v.val ≤ l.val+r ∧ edges hh k i t A r G ∧
      cost hh k i t c A l v = (added i t c A).card + G.card := by
  have lower := TracePlan.least_required hh ok (Replay.Mixed.deep i c).ge
  have upper := ceiling_upper (M := P₀) ok (Replay.Mixed.cap i c) permit.1
  have le : Contains (raise (N₀) r) (M₀) :=
    ⟨fun x on ↦ upper.1 x (lower.1 x on), fun j ↦
      ((lower.2 j).trans (upper.2 j)).trans (Nat.le_add_right _ _)⟩
  obtain ⟨d,cap,G,g,size⟩ := Strata.best_height (T₀).toRight
    (TracePlan.required_cap hh i t) le
  let l : Fin (h+1) := ⟨d-r,Nat.lt_succ_of_le ((Nat.sub_le ..).trans cap)⟩
  let v : Fin (h+1) := ⟨d,Nat.lt_succ_of_le cap⟩
  have order : l ≤ v := Nat.sub_le ..
  have width : v.val ≤ l.val+r := by change d ≤ d-r+r; omega
  have same : Strata.above hh i t v.val ∪ short (D) A i t l.val =
      outside (T₀).toRight (M₀) (raise (N₀) r) d := by
    ext j
    simp only [Strata.above,Lineage.higher,short,mem_union,mem_filter,
      Strata.outside_iff,raise,l,v,← and_or_left,Nat.lt_sub_iff_add_lt]
  refine ⟨l,v,G,order,width,g,le_antisymm ?_ (matching_le width g)⟩
  rw [cost_eq ok permit order,← card_toLeft_add_card_toRight,project_left ok permit,
    project_right ok permit order,same,size]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
