module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBranchAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Branch

variable {d : Nat} {g : Request m q} {a : Axis m q} {v : Bool}
    {live : Event m → Prop} {p : Event m} {M : ArrayAt m q}

namespace Cells

variable {r s : Event m} {f : Axis m q → Prop}

def bit (k : Nat) (a : Axis m q) (v : Bool) (t : Transcript (User m)) :=
  if v then decide (last a.1 t a.2.1 = a.2.2.val+1) else due k a.1 t a.2.1 a.2.2

theorem bit_iff : bit k a v t = true ↔ literal k a t v := by
  cases v <;> simp [bit,literal]

abbrev Mask (m q : Nat) := Axis m q → Bool → Bool → Bool

def Allow (C : Mask m q) (k : Nat) : Event m :=
  fun t ↦ ∀ a v, C a v (bit k a v t) = true

def Box (q k : Nat) (p : Event m) : Prop := ∃ C : Mask m q, ∀ t, p t ↔ Allow C k t

theorem all (P : Prop) : Box (m := m) q k (fun _ ↦ P) := by
  classical
  refine ⟨fun _ _ _ ↦ decide P,fun t ↦ ?_⟩
  exact ⟨fun h _ _ ↦ decide_eq_true h,fun h ↦ of_decide_eq_true (h (0,0,0) false)⟩

theorem Box.and (l : Box q k p) (r : Box q k s) : Box q k (fun t ↦ p t ∧ s t) := by
  obtain ⟨C,left⟩ := l
  obtain ⟨D,right⟩ := r
  refine ⟨fun i v b ↦ C i v b && D i v b,fun t ↦ ?_⟩
  simp only [left,right,Allow,Bool.and_eq_true,forall_and]

theorem every {I : Type} (h : I → Event m) (ok : ∀ j, Box q k (h j)) :
    Box q k (fun t ↦ ∀ j, h j t) := by
  classical
  choose C eq using ok
  refine ⟨fun i v b ↦ decide (∀ j, C j i v b = true),fun t ↦ ?_⟩
  simp only [eq,Allow,decide_eq_true_eq]
  exact ⟨fun a i v j ↦ a j i v,fun a j i v ↦ a i v j⟩

theorem at_bit (i : Axis m q) (v : Bool) (P : Bool → Prop) :
    Box q k (fun t ↦ P (bit k i v t)) := by
  classical
  refine ⟨fun j w b ↦ decide (j = i → w = v → P b),fun t ↦ ?_⟩
  simp only [Allow,decide_eq_true_eq]
  exact ⟨fun h j w e f ↦ by subst j w; exact h,fun h ↦ h i v rfl rfl⟩

theorem offered (P : Prop) (a : Axis m q) (v : Bool) :
    Box q k (fun t ↦ P ∧ literal k a t v) := by
  simpa only [bit_iff] using at_bit (k := k) a v (fun b ↦ P ∧ b = true)

theorem blocked (P : Prop) (a : Axis m q) (v : Bool) :
    Box q k (fun t ↦ ¬ (P ∧ literal k a t v)) := by
  simpa only [bit_iff] using at_bit (k := k) a v (fun b ↦ ¬ (P ∧ b = true))

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
