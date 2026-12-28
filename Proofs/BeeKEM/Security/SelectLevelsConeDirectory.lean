module

public import Proofs.BeeKEM.Security.SelectLevelsConeCausal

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

variable {g : Decoder σ m q}

theorem preselect (W : Law m) (f : Label m σ) (g : Decoder σ m q) (b : Nat) :
    ∃ D : References m q, D.width = (fun z ↦ 2*z^b) ∧
      ∀ z k t, common W f b z k t → ∃ j, D.table z k j = g z k (f z k t) := by
  obtain ⟨C,width,all⟩ := catalog_of_heavy W f b
  obtain ⟨D,le,yes⟩ := C.translate g
  exact ⟨D,le.trans width,fun z k t hit ↦ yes z k _ (show listed f C z k t from all ▸ hit)⟩

noncomputable def frequent (W : Law m) (f : Label m σ) (g : Decoder σ m q) (b : Nat) :=
  (preselect W f g b).choose

theorem frequent_width (W : Law m) (f : Label m σ) (g : Decoder σ m q) (b z : Nat) :
    (frequent W f g b).width z = 2*z^b :=
  congrFun (preselect W f g b).choose_spec.1 z

theorem Resolves.between (ok : Resolves d f g) (W : Law m) (b : Nat) :
    BetweenEvents q (overdue d) ((frequent W f g b).pending noEdit d)
      (omitted (Attention.eligible d) (History.common W f b)) := by
  intro z k pos le t run
  have exactTest := pending_iff (frequent W f g b) d z k pos le t run
  refine ⟨fun late ↦ exactTest.mpr (.inl late),fun pending ↦ ?_⟩
  rcases exactTest.mp pending with late|⟨yes,no⟩
  · exact .inl late
  refine .inr ⟨yes,fun hit ↦ ?_⟩
  obtain ⟨j,eq⟩ := (preselect W f g b).choose_spec.2 z k t hit
  apply no j
  unfold frequent
  rw [eq]
  exact ok z k t yes

noncomputable def causalTables (W : Law m) (d : Target.Selectors m q) (b : Nat) :=
  frequent W (causal d) (decode d) b

end History

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
