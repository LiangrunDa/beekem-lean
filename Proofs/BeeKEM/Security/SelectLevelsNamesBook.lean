module

public import Proofs.BeeKEM.Security.SelectLevelsSeparatorLower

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
variable {B : Nat → Nat} {C : Patterns q} {t : Transcript (User (m z))}

theorem poly (pm : PolyBound m) (pb : PolyBound B) :
    PolyBound (fun z ↦ Separator.width (m z) (B z)) := by
  have u := pm.add (PolyBound.const 1)
  exact (pb.mul ((u.add u).add (PolyBound.const 1))).mul (pm.add (PolyBound.const 2))

noncomputable def book (pm : PolyBound m) (pb : PolyBound B) (C : Patterns q) : Agenda m q where
  items z k := C.items z k ×ˢ Separator.list (m z) (B z)
  width z := C.width z * Separator.width (m z) (B z)
  poly := C.poly.mul (poly pm pb)
  size z k := by
    rw [card_product]
    exact Nat.mul_le_mul (C.size z k) (Separator.size ..)

def tag (d : Target.Selectors m q) : Label m (fun z ↦ Form (q z)) :=
  fun z _ t ↦ Names.form (d z).2.2.1 t

def cost (d : Target.Selectors m q) (z k : Nat) (t : Transcript (User (m z))) :=
  Separator.fee (mandatory (Varying.positive q z) (d z).2.2.1 t) (blocked k t)

def matchesBook (d : Target.Selectors m q) (C : Patterns q) (B : Nat → Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    needs d z k t → History.listed (tag d) C z k t ∧ TracePlan.Regular i t ∧
      Disjoint (untouched i t) (blocked k t) ∧ Separator.fee (untouched i t) (blocked k t) ≤ B z

theorem enough (pm : PolyBound m) (pb : PolyBound B)
    (yes : matchesBook d C B z k t) : regular d (book pm pb C) z k t := by
  intro need
  obtain ⟨mem,reg,free,low⟩ := yes need
  obtain ⟨D,hit,inc,safe⟩ := Separator.all _ _ _ _ free low
  exact ⟨reg,⟨tag d z k t,D⟩,mem_product.mpr ⟨mem,hit⟩,rfl,inc,safe⟩

theorem select (pm : PolyBound m) (pb : PolyBound B)
    (yes : Attention.eligible d z k t) (mem : History.listed (tag d) C z k t) (low : cost d z k t ≤ B z) :
    ∃ j, serves d z k ((plans d (book pm pb C)).table z k j) t := by
  obtain ⟨_,run,hit,notFree,old⟩ := yes
  have valid := (Cone.valid_seed_iff run hit).mpr old
  rw [Cone.encode_seed run hit.2.2] at valid
  have free : Disjoint (mandatory (Varying.positive q z) (d z).2.2.1 t) (blocked k t) :=
    disjoint_left.mpr fun u on ↦ (Names.permits_iff (q := q z)).mp
      (valid.1 u (Names.mem_mandatory.mp on))
  obtain ⟨D,hD,inc,safe⟩ := Separator.all _ _ _ _ free low
  exact handles run ⟨hit,notFree⟩ fun _ ↦
    ⟨⟨tag d z k t,D⟩,mem_product.mpr ⟨mem,hD⟩,rfl,safe,.inr ⟨old,inc⟩⟩

end Shapes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
