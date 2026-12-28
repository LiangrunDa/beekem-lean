module

public import Proofs.BeeKEM.Security.SelectLevelsConeTypical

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

namespace History

open Attention Concentration
open Attention (eligible serves missed captured mass remaining sweep)
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {f : Label m σ} {C : Catalog σ} {a b : Nat}

abbrev Tables (m q : Nat → Nat) (z : Nat) := Seed (m z) (q z) (height q z)

abbrev Decoder (σ : Nat → Type) (m q : Nat → Nat) := ∀ z, Nat → σ z → Tables m q z

def Resolves (d : Target.Selectors m q) (f : Label m σ) (g : Decoder σ m q) :=
  ∀ z k t, Attention.eligible d z k t → Attention.serves d z k (g z k (f z k t)) t

variable {g : Decoder σ m q}

theorem Catalog.translate (C : Catalog σ) (g : Decoder σ m q) :
    ∃ D : References m q, D.width = C.width ∧
      ∀ z k i, i ∈ C.items z k → ∃ j, D.table z k j = g z k i := by
  classical
  choose table use using fun z k ↦ PartialCover.enumerate ((C.items z k).image (g z k))
    (Finset.card_image_le.trans (C.size z k))
  exact ⟨⟨_,C.poly,table⟩,rfl,fun z k i h ↦ use z k _ (Finset.mem_image_of_mem _ h)⟩

theorem Resolves.fixed (ok : Resolves d f g) (C : Catalog σ) :
    Admission.Fixed d (listed f C) := by
  obtain ⟨D,_,use⟩ := C.translate g
  refine ⟨D,fun z k _ _ t need ↦ ?_⟩
  obtain ⟨j,e⟩ := use z k (f z k t) need.1
  exact ⟨j,by rw [e]; exact ok z k t ⟨trivial,need.2⟩⟩

theorem Resolves.common (ok : Resolves d f g) (C : Catalog σ)
    (pm : PolyBound m) (pq : PolyBound q) : Admission.Common d (listed f C) :=
  (Admission.common_iff pm pq).mpr (ok.fixed C)

def region (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ Attention.eligible d z k t

theorem Resolves.focus (ok : Resolves d f g) (hit : Typical q W (region d p) f) :
    Focus W d p := by
  rw [focus_iff,detectable_iff]
  intro a
  obtain ⟨C,few⟩ := hit a
  obtain ⟨D,cover⟩ := ok.fixed C
  refine ⟨D,few.mono fun z k pos ↦ ?_⟩
  let j := clipped q z k
  refine (W z j).mono fun t h ↦ ⟨⟨h.1,h.2.1⟩,fun yes ↦ ?_⟩
  obtain ⟨idx,safe⟩ := cover z j (clipped_pos q z pos) (clipped_le q z k) t ⟨yes,h.2.1.2⟩
  exact h.2.2 idx safe

theorem Resolves.detectable (ok : Resolves d f g) (hit : Typical q W (Attention.eligible d) f) :
    Detectable W d := by
  intro r sub small
  have focus : Focus W d (Attention.eligible d) := ok.focus (hit.mono fun _ _ _ h ↦ h.1)
  exact (focus r ⟨sub,small⟩).mono (mass_mono fun z k _ _ t h ↦ ⟨sub z k t h,h⟩)

end History

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
