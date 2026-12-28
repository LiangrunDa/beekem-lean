module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudGreedy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Isolated

open Attention (Law)
open Finset
variable {W : Law m} {u : Test m q} {E : Library m q}

abbrev ArrayAt (m q : Nat → Nat) (z : Nat) := Slot (q z) → Storage.Table (m z) (q z)

def fits (u : Test m q) (b z k : Nat) (B : ArrayAt m q z) (t : Transcript (User (m z))) :=
  ∀ i : Slot (q z), Screen.Accept k i.val t → u z k i t → near (m := m) (q := q) b z k i (B i) t

def rare (W : Law m) (D : Library m q) (u : Test m q) (b : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ B : ArrayAt m q z,
    (z : ℝ≥0∞)^b * (W z k).value (fun t ↦ excluded D z k t ∧ fits u b z k B t) ≤ 1

noncomputable def combine (D E : Library m q) (pm : PolyBound m) (pq : PolyBound q) (b : Nat) :=
  D.append (E.extend (fun _ ↦ b) (Storage.width_poly pm pq b))

theorem both (C : Covers D u) (pm : PolyBound m) (pq : PolyBound q) (E : Library m q) (b : Nat) :
    Covers (combine D E pm pq b) (fun z k i t ↦ u z k i t ∧ far E b z k i t) := by
  intro z k cap t log i hit no
  have pass := D.append_iff (E.extend (fun _ ↦ b) (Storage.width_poly pm pq b))
    (selector (q := q) m i) z k t
  simp only [Library.serves,at_selector] at pass
  apply pass.mpr
  by_cases first : u z k i t
  · have missing : ¬far E b z k i t := fun h ↦ no ⟨first,h⟩
    rw [far] at missing
    push Not at missing
    exact Or.inr ((Storage.product_iff (E.entry z) (R := b) log hit).mpr missing)
  exact Or.inl (C cap log hit first)

theorem refine_book (C : Covers D u) (pm : PolyBound m) (pq : PolyBound q) (W : Law m) (b : Nat) :
    ∃ F : Library m q, Covers F u ∧
      ∀ z k, k ≤ q z+2 → ∀ B : ArrayAt m q z, (z : ℝ≥0∞)^b *
        (W z k).value (fun t ↦ Timing.Actual t.dag t.log ∧ excluded F z k t ∧ fits u b z k B t) ≤ 1 := by
  obtain ⟨E,low⟩ := greedy W pq b
  have pass := both C pm pq E b
  refine ⟨combine D E pm pq b,fun _ _ cap _ log _ hit no ↦
    pass cap log hit fun yes ↦ no yes.1,fun z k cap B ↦ ?_⟩
  refine le_trans ?_ (low z k cap B)
  refine mul_le_mul_right ((W z k).mono ?_) _
  rintro t ⟨log,bad,nearby⟩
  obtain ⟨i,hit,large,away⟩ := pass.missed cap log bad
  exact ⟨i,hit,away,nearby i hit large⟩

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
