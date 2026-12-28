module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsAll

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

section
variable {X Y : Type} [Fintype X] [DecidableEq Y]

def bins (f : X → Y) (y : Y) := Fintype.card {x // f x = y}

theorem bins_cap (f : X → Y) (y : Y) : bins f y ≤ Fintype.card X :=
  Fintype.card_subtype_le _

theorem permute_iff {f g : X → Y} :
    bins f = bins g ↔ ∃ σ : Equiv.Perm X, ∀ x, f (σ x) = g x := by
  constructor
  · intro eq
    let e (y : Y) : {x // g x = y} ≃ {x // f x = y} :=
      Fintype.equivOfCardEq (congrFun eq.symm y)
    let σ := (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
    exact ⟨σ,fun x ↦ (e (g x) ⟨x,rfl⟩).property⟩
  rintro ⟨σ,eq⟩
  funext y
  have e : {x // g x = y} ≃ {x // f x = y} :=
    { toFun := fun x ↦ ⟨σ x.val,(eq _).trans x.property⟩
      invFun := fun x ↦ ⟨σ.symm x.val,by rw [← eq,σ.apply_symm_apply,x.property]⟩
      left_inv := fun _ ↦ Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (σ.apply_symm_apply _) }
  exact Fintype.card_congr e.symm

end

abbrev Group (m q : Nat) := Equiv.Perm (User m) × Equiv.Perm (Slot q)

def act (g : Group m q) (c : Seed m q h) : Seed m q h :=
  (fun b ↦ c.1 (g.1 b),fun j ↦ c.2 (g.2 j))

theorem act_mul (g u : Group m q) (c : Seed m q h) : act g (act u c) = act (u*g) c := rfl

theorem act_one (c : Seed m q h) : act 1 c = c := rfl

abbrev Shape (m q d : Nat) := (Bool → Fin (m+2)) × (Fin (d+1) → Fin (q+2))

def shape (c : Seed m q d) : Shape m q d :=
  (fun b ↦ ⟨bins c.1 b, Nat.lt_succ_of_le (by
    simpa only [User,Fintype.card_fin] using bins_cap c.1 b)⟩,
   fun l ↦ ⟨bins c.2 l, Nat.lt_succ_of_le (by
    simpa only [Slot,Fintype.card_fin] using bins_cap c.2 l)⟩)

theorem shape_iff {c e : Seed m q d} :
    shape c = shape e ↔ ∃ g, act g c = e := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    obtain ⟨σ,left⟩ := permute_iff.mp
      (show bins c.1 = bins e.1 from funext fun u ↦ congrArg Fin.val (congrFun a u))
    obtain ⟨τ,right⟩ := permute_iff.mp
      (show bins c.2 = bins e.2 from funext fun u ↦ congrArg Fin.val (congrFun b u))
    exact ⟨(σ,τ),Prod.ext (funext left) (funext right)⟩
  rintro ⟨g,rfl⟩
  have a : bins c.1 = bins (act g c).1 := permute_iff.mpr ⟨g.1,fun _ ↦ rfl⟩
  have b : bins c.2 = bins (act g c).2 := permute_iff.mpr ⟨g.2,fun _ ↦ rfl⟩
  exact Prod.ext (funext fun u ↦ Fin.ext (congrFun a u)) (funext fun u ↦ Fin.ext (congrFun b u))

theorem shape_card (m q d : Nat) :
    Fintype.card (Shape m q d) = (m+2)^2 * (q+2)^(d+1) := by
  simp only [Shape,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
