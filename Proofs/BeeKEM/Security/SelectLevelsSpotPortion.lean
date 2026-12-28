module

public import Proofs.BeeKEM.Security.SelectLevelsSpotPools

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

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

variable {d : Target.Selectors m q} {p r : PublicEvent m} {u : Test m q}

def Reads (u : Test m q) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, Attention.eligible d z k t →
    ((u.run z k t).value = true ↔ p z k t)

def portion (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ Attention.eligible d z k t ∧ p z k t

def Same (q : Nat → Nat) (p r : PublicEvent m) :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → p z k = r z k

theorem Same.transfer (eq : Same q p r) (F : Score m)
    (small : WindowSmall q (fun z k ↦ F z k (p z k))) :
    WindowSmall q (fun z k ↦ F z k (r z k)) := by
  obtain ⟨a,sa,ha⟩ := small
  exact ⟨a,sa,fun z k pos le ↦ by simpa only [eq z k pos le] using ha z k pos le⟩

theorem Same.variation (eq : Same q p r) (d : Target.Selectors m q) (G : Grouping m q)
    (F : Score m) (small : WindowSmall q (Spot.variation d p G F)) :
    WindowSmall q (Spot.variation d r G F) :=
  eq.transfer (fun z k f ↦ ∑ j, |F z k (fun t ↦ f t ∧ label d G z k t = j)|) small

variable (pm : PolyBound m) (pq : PolyBound q) (common : Admission.Common d p)

noncomputable def catalog : References m q :=
  Classical.choose ((Admission.common_iff pm pq).mp common)

theorem exact_portion (read : Reads u d p) :
    Same q (piece d (catalog pm pq common) u) (portion d p) := by
  intro z k pos le
  funext t
  apply propext
  constructor
  · exact fun yes ↦ ⟨yes.1,(read z k pos le t yes.1).mp yes.2.1⟩
  rintro ⟨ok,yes⟩
  exact ⟨ok,(read z k pos le t ok).mpr yes,
    (Classical.choose_spec ((Admission.common_iff pm pq).mp common)) z k pos le t ⟨yes,ok.2⟩⟩

include pm pq in
theorem piece_common (C : References m q) (u : Test m q) :
    Admission.Common d (piece d C u) :=
  (Admission.common_iff pm pq).mpr ⟨C,fun _ _ _ _ _ yes ↦ yes.1.2.2⟩

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
