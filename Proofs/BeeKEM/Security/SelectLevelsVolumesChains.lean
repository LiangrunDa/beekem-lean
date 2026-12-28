module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesSwap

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

variable {α : Type} [Fintype α] {F : α → Seed m q h} {u : α}

variable {p : Slot q → Slot q → Prop} {e : Slot q × Slot q}

theorem chain_bound (sym : symmetric F) (A : User m → Bool) (g : Matching p S G) :
    2^G.card * (chains F A G).card ≤ (grouped F A).card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases live : (chains F A G).Nonempty
    · obtain ⟨u,yes⟩ := live
      by_cases ne : G.Nonempty
      · obtain ⟨e,top⟩ := start (mem_chains.mp yes).2 ne
        have less := ih _ (erase_ssubset top.1) (g.subset (erase_subset _ _))
        rw [← card_erase_add_one top.1,pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ (twice sym A g top)).trans less
      classical
      rw [not_nonempty_iff_eq_empty.mp ne,card_empty,pow_zero,one_mul]
      exact card_le_card (filter_subset _ _)
    simp [not_nonempty_iff_eq_empty.mp live]

theorem descends_of_valid (hh : 0 < h) (ok : (D).Valid (P₀))
    (g : edges hh k i t c.1 r G) : descends c G := by
  have low := TracePlan.least_required hh ok (Replay.Mixed.deep i c).ge
  have high := ceiling_upper (A := c.1) ok (Replay.Mixed.cap i c) (fun _ ↦ id)
  intro e he
  obtain ⟨left,right,edge⟩ := g.edges e he
  have eq := (Density.encode_own i t c).2
  change (c.2 e.2).val < (c.2 e.1).val
  rw [eq _ left,eq _ right]
  exact ((high.2 e.2).trans (Nat.le_add_right _ r)).trans_lt (edge.trans_le (low.2 e.1))

theorem added_zero (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) :
    added i t c c.1 = ∅ := by simp [added]

theorem witness (ok : (D).Valid (P₀)) (no : ¬ fits hh r k R i t c) :
    ∃ G, edges hh k i t c.1 r G ∧ R < G.card := by
  by_contra! small
  exact no ⟨c.1,⟨fun _ ↦ id,ok.1⟩,fun G g ↦ by
    rw [added_zero,card_empty,zero_add]; exact small G g⟩

noncomputable def outliers (hh : 0 < h) (F : α → Seed m q h) (r k R : Nat) (i : Slot q)
    (t : Transcript (User m)) : Finset α := by
  classical
  exact (LayerCuts.sampleSet F k i t).filter fun u ↦ ¬ fits hh r k R i t (F u)

theorem mem_outliers (run : Replay.RealLog q hh k t) :
    u ∈ outliers hh F r k R i t ↔ (D).Valid (encode i (F u)) ∧ ¬ fits hh r k R i t (F u) := by
  classical
  rw [outliers,mem_filter,LayerCuts.accepted_iff run]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
