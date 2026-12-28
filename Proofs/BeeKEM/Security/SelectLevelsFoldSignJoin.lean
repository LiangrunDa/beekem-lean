module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignFirst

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

variable {e : Axis m q → Word m q d → Event m}

def piece (i : Slot q) (M : ArrayAt m q) (k : Nat) (f : Axis m q → Prop)
    (e : Axis m q → Word m q d → Event m) (w : Word m q (d+1)) : Event m :=
  (w 0).elim (fun _ ↦ False) fun a t ↦ First (test i M k f) a t ∧ e a (Fin.tail w) t

theorem cons_piece (w : Word m q d) :
    piece i M k f e (Fin.cons (some a) w) t ↔
      First (test i M k f) a t ∧ e a w t := by
  simp only [piece,Fin.cons_zero,Option.elim_some,Fin.tail_cons]

theorem tail {w : Word m q (d+1)} (yes : piece i M k f e w t) :
    ∃ a, w 0 = some a ∧ First (test i M k f) a t ∧ e a (Fin.tail w) t := by
  unfold piece at yes
  cases h : w 0 with
  | none => rw [h] at yes; exact False.elim yes
  | some a => rw [h] at yes; exact ⟨a,rfl,yes⟩

theorem unique_piece (ok : ∀ a, Unique (e a)) :
    Unique (piece i M k f e) := by
  intro t x y hx hy
  obtain ⟨a,ax,first,l⟩ := tail hx
  obtain ⟨a',ay,first',r⟩ := tail hy
  obtain rfl := unique_first first first'
  have same := ok a t _ _ l r
  funext j
  refine Fin.cases (ax.trans ay.symm) ?_ j
  exact fun j ↦ congrFun same j

theorem merge (empty : ¬ live (fun _ ↦ False)) (up : Upward live)
    (small : ∀ a, Small q k live (child (focus i) k p a (opp M a)) (e a)) :
    Small q k live p (piece i M k f e) where
  unique := unique_piece (fun a ↦ (small a).unique)
  box w := by
    unfold piece
    cases w 0 with
    | none => exact all False
    | some a => exact (first_box ..).and ((small a).box _)
  low w := by
    unfold piece
    cases w 0 with
    | none => simpa only [Option.elim_none,and_false] using empty
    | some a =>
      refine fun large ↦ (small a).low (Fin.tail w) (up ?_ large)
      rintro t ⟨hp,first,yes⟩
      exact ⟨⟨hp,first.1.1.2,first.1.2⟩,yes⟩

end Cells

end Branch

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
