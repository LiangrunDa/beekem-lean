module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsOne

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

open Intervals (mix component mix_dense component_iff)

section
variable {I : Type} {X : I → Type} {A : ∀ j, X j → Seed m q h}

theorem mix_symmetric (sym : ∀ j, symmetric (A j)) :
    symmetric (mix (component A)) := by
  intro g
  choose f inj eq using fun j ↦ sym j g
  refine ⟨fun u ↦ (u.1,fun j ↦ f j (u.2 j)),?_,?_⟩
  · intro u v e
    exact Prod.ext (Prod.mk.inj e).1 (funext fun j ↦
      inj j (congrFun (Prod.mk.inj e).2 j))
  exact fun u ↦ eq u.1 (u.2 u.1)

end

abbrev Options (q h : Nat) := Fin (h+1) × Fin (q+2)

abbrev Cell (m q h : Nat) (o : Options q h) :=
  Book m q h o.1.val o.2.val × Group m q

abbrev Space (m q h : Nat) := Options q h × (∀ o, Cell m q h o)

noncomputable def sampler (m q h : Nat) (o : Options q h) : Cell m q h o → Seed m q h :=
  universal m q h o.1.val o.2.val

noncomputable def pool (m q h : Nat) : Space m q h → Seed m q h :=
  mix (component (sampler m q h))

theorem pool_symmetric (m q h : Nat) : symmetric (pool m q h) :=
  mix_symmetric (A := sampler m q h) fun j ↦ universal_symmetric m q h j.1.val j.2.val

theorem pool_dense {L : Nat} (cut : d ≤ h) (len : r ≤ q+1)
    (yes : Dense (universal m q h d r) L k 0 i t) :
    Dense (pool m q h) ((h+1)*(q+2)*L) k 0 i t := by
  let o : Options q h := (⟨d,Nat.lt_succ_of_le cut⟩,⟨r,Nat.lt_succ_of_le len⟩)
  have live : ∀ j, Nonempty (Cell m q h j) := fun _ ↦ inferInstance
  have ok := (component_iff (f := sampler m q h) (j := o)).mpr yes
  have all := mix_dense (f := component (sampler m q h)) (y := o) ok
  simp only [Options,Fintype.card_prod,Fintype.card_fin] at all
  exact all

def choice (h d B k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (F : α → Seed m q h),
    symAt d F ∧ Dense F B k 0 i t

def bill (hh : 0 < h) (d : Nat) (i : Slot q) (t : Transcript (User m)) :=
  price m q h d (Strata.above hh i t d).card

def fits (hh : 0 < h) (k B : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ d ≤ h, ∃ L, choice h d L k i t ∧ bill hh d i t * L ≤ B

theorem dense (run : Replay.RealLog q hh k t) (ok : fits hh k B i t) :
    Dense (pool m q h) ((h+1)*(q+2)*B) k 0 i t := by
  obtain ⟨d,cut,L,⟨α,inst,ne,F,sym,hit⟩,low⟩ := ok
  have len : (Strata.above hh i t d).card ≤ q+1 := by
    simpa only [Slot,Fintype.card_fin] using card_le_univ (Strata.above hh i t d)
  exact le_trans (pool_dense cut len (universal_dense run le_rfl sym hit))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
