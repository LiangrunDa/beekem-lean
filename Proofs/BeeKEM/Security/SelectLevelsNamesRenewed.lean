module

public import Proofs.BeeKEM.Security.SelectLevelsNamesBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Shapes

open History (Catalog Label Decoder Resolves)
open Attention (eligible serves noEdit pending_iff)
open Names (Form FitsEntry untouched mandatory)
open LeafChoice (blocked)

variable {d : Target.Selectors m q} {z k : Nat}

open Finset
open TracePlan (members)
open Participation (authors)

def single (s : ∀ z, Nat → Form (q z)) : Patterns q where
  items z k := {s z k}
  width _ := 1
  poly := PolyBound.const 1
  size _ _ := (card_singleton _).le

def closed (m : Nat → Nat) (C : Patterns q) : Agenda m q where
  items z k := C.items z k ×ˢ {∅}
  width := C.width
  poly := C.poly
  size z k := by rw [card_product,card_singleton,mul_one]; exact C.size z k

def renewed (d : Target.Selectors m q) (C : Patterns q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    needs d z k t → History.listed (tag d) C z k t ∧ TracePlan.Regular i t ∧
      members i t ⊆ authors i t

theorem renewed_iff {C : Patterns q} {t : Transcript (User (m z))} :
    renewed d C z k t ↔ regular d (closed m C) z k t := by
  constructor
  · intro ok need
    obtain ⟨mem,reg,live⟩ := ok need
    have empty : untouched (d z).2.2.1 t = ∅ := sdiff_eq_empty_iff_subset.mpr live
    exact ⟨reg,⟨tag d z k t,∅⟩,mem_product.mpr ⟨mem,mem_singleton_self _⟩,rfl,empty.subset,
      disjoint_empty_left _⟩
  intro ok need
  obtain ⟨reg,e,mem,eq,inc,_⟩ := ok need
  obtain ⟨s,A⟩ := e
  obtain ⟨inside,empty⟩ := mem_product.mp mem
  have zero : A = ∅ := mem_singleton.mp empty
  subst A
  have selected : tag d z k t = s := eq
  exact ⟨show tag d z k t ∈ C.items z k from selected.symm ▸ inside,reg,sdiff_eq_empty_iff_subset.mp (subset_empty.mp inc)⟩

theorem single_iff (d : Target.Selectors m q) (s : ∀ z, Nat → Form (q z))
    (z k : Nat) (t : Transcript (User (m z))) :
    renewed d (single s) z k t ↔ (needs d z k t →
      Names.form (d z).2.2.1 t = s z k ∧ TracePlan.Regular (d z).2.2.1 t ∧
        members (d z).2.2.1 t ⊆ authors (d z).2.2.1 t) := by
  simp only [renewed,History.listed,single,mem_singleton,tag]

theorem one_width (d : Target.Selectors m q) (s : ∀ z, Nat → Form (q z)) :
    (plans d (closed m (single s))).width = fun _ ↦ 1 := (width d _)

end Shapes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
