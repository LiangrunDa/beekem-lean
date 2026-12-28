module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesMinimum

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

variable {α : Type} [Fintype α] {F : α → Seed m q h} {u : α}

def adjustable (hh : 0 < h) (W k R : Nat) (i : Slot q) (t : Transcript (User m))
    (c : Seed m q h) :=
  (Evidence.byLog q h k t).Valid (encode i c) ∧ ∃ l v : Fin (h+1), l ≤ v ∧
    volume (crop l v c) ≤ W ∧ ∃ A, permits (Evidence.byLog q h k t) c A ∧
      cost hh k i t c A l v ≤ R

noncomputable def useful (hh : 0 < h) (F : α → Seed m q h) (W k R : Nat)
    (i : Slot q) (t : Transcript (User m)) : Finset α := by
  classical
  exact univ.filter fun u ↦ adjustable hh W k R i t (F u)

theorem mem_useful :
    u ∈ useful hh F W k R i t ↔ adjustable hh W k R i t (F u) := by
  classical
  simp [useful]

def options (F : α → Seed m q h) (x : (Fin (h+1) × Fin (h+1)) × α) : Seed m q h :=
  crop x.1.1 x.1.2 (F x.2)

omit [Fintype α] in
theorem options_symm (sym : symmetric F) : symmetric (options F) := by
  intro g
  obtain ⟨f,inj,eq⟩ := sym g
  refine ⟨fun u ↦ (u.1,f u.2),fun _ _ e ↦ Prod.ext (Prod.mk.inj e).1
    (inj (Prod.mk.inj e).2),?_⟩
  intro u
  exact congrArg (crop u.1.1 u.1.2) (eq u.2)

theorem adapt_count (run : Replay.RealLog q hh k t) (F : α → Seed m q h) (W R : Nat) :
    (useful hh F W k R i t).card ≤ (cheap (options F) W k R i t).card := by
  classical
  have lift (u : α) : ∃ p : Fin (h+1) × Fin (h+1), u ∈ useful hh F W k R i t →
      (p,u) ∈ cheap (options F) W k R i t := by
    by_cases yes : u ∈ useful hh F W k R i t
    · obtain ⟨ok,l,v,le,small,low⟩ := mem_useful.mp yes
      exact ⟨(l,v),fun _ ↦ mem_cheap.mpr ⟨(crop_iff run ok le).mpr low,small⟩⟩
    exact ⟨(0,0),fun mem ↦ (yes mem).elim⟩
  choose p enter using lift
  exact card_le_card_of_injOn (fun u ↦ (p u,u)) (fun u mem ↦ enter u mem)
    (fun _ _ _ _ e ↦ congrArg Prod.snd e)

theorem adapt [Nonempty α] (run : Replay.RealLog q hh k t) (sym : symmetric F)
    (ok : Fintype.card α ≤ B * (useful hh F W k R i t).card) :
    possible h W ((h+1)^2*B) k R i t := by
  apply to_orbit (options_symm sym)
  unfold many
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,pow_two,mul_assoc _ B]
  exact Nat.mul_le_mul_left _ (le_trans ok (Nat.mul_le_mul_left _ (adapt_count run F W R)))

def localCrop (hh : 0 < h) (W B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (G : β → Seed m q h),
    symmetric G ∧ Fintype.card β ≤ B * (useful hh G W k R i t).card

theorem localCrop.possible (run : Replay.RealLog q hh k t) (ok : localCrop hh W B k R i t) :
    Volumes.possible h W ((h+1)^2*B) k R i t := by
  obtain ⟨β,inst,ne,G,sym,yes⟩ := ok
  exact adapt run sym yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
