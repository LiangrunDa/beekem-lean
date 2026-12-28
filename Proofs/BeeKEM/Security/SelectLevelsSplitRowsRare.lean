module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsPlayer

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

namespace Prefixes

open Attention (noEdit)
open SplitRows (rowFee separation)
open LeafChoice (blocked)
open Names (untouched)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

open Exclusion (Prior)
open SplitRows (qualified mem_qualified)
open Finset

variable {D : Nat → Prior m q} {U : Nat → Nat}

def diagonal (a : Nat) : Limits := ⟨Exclusion.scale a,Exclusion.scale a⟩

def tests (d : Target.Selectors m q) (D : Nat → Prior m q) (a : Nat) : PublicEvent m :=
  fun z k t ↦ Exclusion.somePrior d D a z k t ∨ census d (diagonal a) z k t

theorem tests_common (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q)
    (D : Nat → Prior m q) (a : Nat) : Admission.Common d (tests d D a) :=
  Exclusion.common_or pm pq (Exclusion.some_common pm pq d D a) (common pm pq _ d)

def rare (d : Target.Selectors m q) (U : Nat → Nat) (p : PublicEvent m) :=
  ∀ z k t, p z k t →
    let Z := z^(U z)+1
    let i := (d z).2.2.1
    Z * (qualified (q z) (height q z) k Z i t).card < Fintype.card (Separator.Order (m z))

theorem conditions (no : Exclusion.restricts d (tests d D) U p) :
    Exclusion.pointwise d D U p ∧ rare d U p := by
  constructor
  · apply Exclusion.restricts.pointwise
    intro z k t yes
    obtain ⟨big,none⟩ := no z k t yes
    exact ⟨big,fun a low seen ↦ none a low (.inl seen)⟩
  intro z k t yes
  exact lt_of_not_ge fun le ↦ (no z k t yes).2 (U z) le_rfl (.inr le)

theorem rare.eventually (ok : rare d U p) (rise : Growing U) (J : Limits) :
    ∃ N, ∀ z ≥ N, ∀ k t, p z k t → ¬ census d J z k t := by
  obtain ⟨l,first⟩ := Exclusion.superpoly rise J.orders.poly
  obtain ⟨w,second⟩ := Exclusion.superpoly rise J.rows.poly
  refine ⟨max l w,fun z hz k t yes enough ↦ ?_⟩
  obtain ⟨lo,hi⟩ := max_le_iff.mp hz
  refine (ok z k t yes).not_ge (le_trans enough (Nat.mul_le_mul (first z lo).le
    (card_le_card ?_)))
  intro σ mem
  obtain ⟨a,M,good,eq,small⟩ := mem_qualified.mp mem
  exact mem_qualified.mpr ⟨a,M,good,eq,small.trans (second z hi).le⟩

theorem rare.large (ok : rare d U p) (yes : p z k t) (need : Attention.eligible d z k t) :
    let Z := z^(U z)+1
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Z < separation hh k i t ∨ Z < 3^(Activity.earlier i t).card * TracePlan.volume hh i t := by
  have good := Retention.mandatory (Varying.positive q z)
    ((need.2.1.checked need.2.2.1).mpr need.2.2.2.2)
  exact or_iff_not_imp_left.mpr fun sep ↦ lt_of_not_ge fun low ↦
    (ok z k t yes).not_ge ((SplitRows.enough_iff good
      ((SplitRows.row_volume ..).trans low)).mpr (le_of_not_gt sep))

end Prefixes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
