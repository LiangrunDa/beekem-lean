module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesBooks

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

def descends (c : Seed m q h) (G : Finset (Slot q × Slot q)) :=
  ∀ e ∈ G, c.2 e.2 < c.2 e.1

def first (G : Finset (Slot q × Slot q)) (e : Slot q × Slot q) :=
  e ∈ G ∧ ∀ w ∈ G, w.2 ≠ e.1

theorem start (ok : descends c G) (ne : G.Nonempty) : ∃ e, first G e := by
  obtain ⟨e,mem,big⟩ := G.exists_max_image (fun w ↦ c.2 w.1) ne
  refine ⟨e,mem,fun w hw eq ↦ ?_⟩
  have low := (ok w hw).trans_le (big w hw)
  exact (ne_of_lt low) (congrArg c.2 eq)

def flip (e : Slot q × Slot q) : Histograms.Group m q :=
  (1,Equiv.swap e.1 e.2)

theorem reversed (ok : descends c G) (mem : e ∈ G) : ¬ descends (act (flip e) c) G := by
  intro holds
  have ord := holds e mem
  simp only [act,flip,Equiv.swap_apply_left,Equiv.swap_apply_right] at ord
  exact (ok e mem).not_ge ord.le

theorem flip_rest (g : Matching p S G) (top : first G e) (ok : descends c G) :
    descends (act (flip e) c) (G.erase e) := by
  intro w hw
  obtain ⟨ne,mem⟩ := mem_erase.mp hw
  have ll : w.1 ≠ e.1 := fun eq ↦ ne (g.left mem top.1 eq)
  have rr : w.2 ≠ e.2 := fun eq ↦ ne (g.right mem top.1 eq)
  have rl := top.2 w mem
  simp only [act,flip,Equiv.swap_apply_of_ne_of_ne rl rr]
  apply (ok w mem).trans_le
  by_cases eq : w.1 = e.2
  · rw [eq,Equiv.swap_apply_right]
    exact (ok e top.1).le
  rw [Equiv.swap_apply_of_ne_of_ne ll eq]

def grouped (F : α → Seed m q h) (A : User m → Bool) :=
  univ.filter fun u ↦ (F u).1 = A

noncomputable def chains (F : α → Seed m q h) (A : User m → Bool)
    (G : Finset (Slot q × Slot q)) : Finset α := by
  classical
  exact (grouped F A).filter fun u ↦ descends (F u) G

theorem mem_chains :
    u ∈ chains F A G ↔ (F u).1 = A ∧ descends (F u) G := by
  classical
  simp only [chains,grouped,mem_filter,mem_univ,true_and]

theorem twice (sym : symmetric F) (A : User m → Bool) (g : Matching p S G)
    (top : first G e) :
    2 * (chains F A G).card ≤ (chains F A (G.erase e)).card := by
  classical
  obtain ⟨f,inj,eq⟩ := sym (flip e)
  have left : chains F A G ⊆ chains F A (G.erase e) := by
    intro u hit
    obtain ⟨mask,ok⟩ := mem_chains.mp hit
    exact mem_chains.mpr ⟨mask,fun w hw ↦ ok w (mem_of_mem_erase hw)⟩
  have right : (chains F A G).image f ⊆ chains F A (G.erase e) := by
    intro x hx
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨mask,ok⟩ := mem_chains.mp mem
    rw [mem_chains,eq]
    exact ⟨mask,flip_rest g top ok⟩
  have disj : Disjoint (chains F A G) ((chains F A G).image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,mem,rfl⟩ := mem_image.mp hy
    have bad := (mem_chains.mp hx).2
    rw [eq] at bad
    exact reversed (mem_chains.mp mem).2 top.1 bad
  have le := card_le_card (union_subset left right)
  rw [card_union_of_disjoint disj,card_image_of_injective _ inj,← two_mul] at le
  exact le

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
