module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ordinary

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

section Support

variable {P : Suite} {n m q h k w : Nat}

def idealKept (q k : Nat) (Y : Fin w → Joint.Pair m) (E : Fin w → Bool) : Set (Trace m) :=
  {v | Game.Accept k true v ∧ possible q k v = true ∧
    ∃ i, E i = false ∧ Y i false = v}

def origin (i : Seed n w (q+1)) : Fin w := (ticket n w (q+1) i).1

theorem realized (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1)) (X : Fin w → Draw P m q h)
    (i : Seed n w (q+1)) (b : Bool) :
    ∃ j : Seed n w (q+1), origin j = origin i ∧
      Joint.run k G f A (sample X j) false = Joint.run k G f A (sample X i) b := by
  let ω := sample X i
  obtain ⟨y,eq⟩ := Residual.realized G f (fun x ↦ A (Derived.tags x)) k
    ω.1 ω.2 (fun _ ↦ b)
  let u := fun r : Fin (q+1) ↦ y r.val
  let j := (ticket n w (q+1)).symm (origin i,u)
  have pick : ticket n w (q+1) j = (origin i,u) := Equiv.apply_symm_apply _ _
  have same : Before (q+1) (sample X j) (ω.1,y) := by
    simp only [sample,pick]
    exact ⟨rfl,fun r hr ↦ cat_before u (fun _ _ ↦ false) ⟨r,hr⟩⟩
  refine ⟨j,by unfold origin; rw [pick]; rfl,?_⟩
  rw [Joint.joint_prefix k G f A lim _ _ same]
  exact eq.symm

theorem kept_eq (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1)) (X : Fin w → Draw P m q h) (E : Fin w → Bool) :
    let Y := fun i : Seed n w (q+1) ↦ Joint.run k G f A (sample X i)
    kept q k Y (E ∘ origin) = idealKept q k Y (E ∘ origin) := by
  intro Y
  ext v
  constructor
  · rintro ⟨win,yes,i,h,b,rfl⟩
    obtain ⟨j,start,endV⟩ := realized k G f A lim X i b
    exact ⟨win,yes,j,by rw [Function.comp_apply,start]; exact h,endV⟩
  rintro ⟨win,yes,i,h,rfl⟩
  exact ⟨win,yes,i,h,false,rfl⟩

theorem portion_origin (n q : Nat) (E : Fin w → Bool) :
    Tally.portion (fun i : Seed n w (q+1) ↦ E (origin i)) = Tally.portion E := by
  let V := Fin (q+1) → Bits n
  have : Nonempty V := ⟨fun _ _ ↦ false⟩
  have eq : Tally.portion (fun i : Seed n w (q+1) ↦ E (origin i)) =
      Tally.portion (fun i : Fin w × V ↦ E i.1) := by
    unfold Tally.portion
    rw [Fintype.card_congr (ticket n w (q+1))]
    apply congrArg (fun a : Nat ↦ (a : ℝ) / (Fintype.card (Fin w × V) : ℝ))
    apply Finset.card_bij' (fun i _ ↦ ticket n w (q+1) i)
      (fun j _ ↦ (ticket n w (q+1)).symm j)
    · exact fun i h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro j hj
      apply Finset.mem_filter.mpr
      simpa only [origin,Equiv.apply_symm_apply,Finset.mem_univ] using Finset.mem_filter.mp hj
    · exact fun i _ ↦ Equiv.symm_apply_apply _ _
    · exact fun i _ ↦ Equiv.apply_symm_apply _ _
  rw [eq]
  have pos : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have set : Tally.yes (fun i : Fin w × V ↦ E i.1) = (Tally.yes E) ×ˢ Finset.univ := by
    ext i
    simp [Tally.yes]
  rw [Tally.portion,set,Finset.card_product,Finset.card_univ,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ pos]
  rfl

end Support

variable {P : Nat → Suite} {bits m q h w : Nat → Nat}

def IdealWidth (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ (B : Nat → Nat) (E : ∀ z, Nat → Fin (w z) → Bool), PolyBound B ∧ Risk.SmallCount q E ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      sparse (observation (m z) (q z)) k
        (idealKept (q z) k (Y z k) (E z k ∘ origin)) (B z)

def IdealSupport (m q : Nat → Nat) (Y : Pairs bits m q w) : Prop :=
  ∃ (B : Nat → Nat), PolyBound B ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 →
      sparse (observation (m z) (q z)) k
        (idealKept (q z) k (Y z k) (fun _ ↦ false)) (B z)

theorem IdealSupport.width {Y : Pairs bits m q w} (ok : IdealSupport m q Y) :
    IdealWidth m q Y := by
  obtain ⟨B,p,all⟩ := ok
  refine ⟨B,fun _ _ _ ↦ false,p,?_,all⟩
  exact fun _ ↦ ⟨0,fun _ _ _ _ _ ↦ by simp [Tally.yes]⟩

variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {X : Drawers P m q h w}
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))

include lim

theorem IdealSupport.finite (ok : IdealSupport m q (runs hh K e f A X)) :
    FiniteWidth m q (runs hh K e f A X) := by
  obtain ⟨B,p,all⟩ := ok
  apply no_loss p
  intro z k lo up
  have eq := kept_eq k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) (A z) (lim z) (X z) (fun _ ↦ false)
  exact eq.symm ▸ all z k lo up

theorem IdealWidth.finite (pw : ∀ z, 0 < w z) (ok : IdealWidth m q (runs hh K e f A X)) :
    FiniteWidth m q (runs hh K e f A X) := by
  obtain ⟨B,E,p,rare,all⟩ := ok
  refine ⟨B,fun z k ↦ E z k ∘ origin,p,?_,?_⟩
  · apply (Risk.count_iff _ (positive bits q pw)).mp
    have h := (Risk.count_iff E (fun z ↦ by rw [Fintype.card_fin]; exact pw z)).mpr rare
    have eq : (fun z k ↦ Tally.portion
        (fun i : Seed (bits z) (w z) (q z+1) ↦ E z k (origin i))) =
        fun z k ↦ Tally.portion (E z k) :=
      funext fun z ↦ funext fun k ↦ portion_origin _ _ _
    rw [← eq] at h
    exact h
  intro z k lo up
  have eq := kept_eq k (generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (f z) (A z) (lim z) (X z) (E z k)
  exact eq.symm ▸ all z k lo up

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Ordinary
