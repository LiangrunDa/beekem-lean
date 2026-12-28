module

public import Proofs.BeeKEM.Security.SelectLevelsFocusDistance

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

open Attention (Law Focus Diffuse remaining Slowly)
open Finset

variable {W : Law m} {d : Target.Selectors m q} {G : Grouping m q} {p r : PublicEvent m}
    {u : Test m q} {F : Score m} {R : Nat → Nat}

def tail (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (R : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ remaining W d R z k t

theorem diffuse_tail (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (rise : Growing R) :
    Diffuse W d (tail W d p R) :=
  (Attention.diffuse_remaining W d rise).sub (fun _ _ _ yes ↦ yes.2)

theorem tail_sub (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (R : Nat → Nat) (z k t) (yes : tail W d p R z k t) : portion d p z k t :=
  ⟨Attention.remaining_sub W d R z k t yes.2,yes.1⟩

theorem off_tail (read : Reads u d p) (W : Law m) (R : Nat → Nat)
    (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2) (t : Transcript (User (m z))) :
    (portion d p z k t ∧ ¬ tail W d p R z k t) ↔
      piece d (Attention.sweep W d (R z)) u z k t := by
  constructor
  · rintro ⟨⟨ok,yes⟩,no⟩
    exact ⟨ok,(read z k pos le t ok).mpr yes,not_not.mp fun none ↦
      no ⟨yes,ok,fun j hit ↦ none ⟨j,hit⟩⟩⟩
  rintro ⟨ok,pass,j,hit⟩
  exact ⟨⟨ok,(read z k pos le t ok).mp pass⟩,fun inside ↦ inside.2.2 j hit⟩

theorem distance_eq (read : Reads u d p) (W : Law m) (R : Nat → Nat)
    (G : Grouping m q) (z k : Nat) (pos : 1 ≤ k) (le : k ≤ q z+2)
    (add : Additive (F z k)) :
    distance d (portion d p) (tail W d p R) G F z k =
      variation d (piece d (Attention.sweep W d (R z)) u) G F z k := by
  refine sum_congr rfl fun j _ ↦ congrArg _ ?_
  unfold component
  rw [add.remove (fun t yes ↦ ⟨tail_sub W d p R z k t yes.1,yes.2⟩)]
  congr 1
  funext t
  apply propext
  rw [← off_tail read W R z k pos le]
  exact ⟨fun h ↦ ⟨⟨h.1.1,fun yes ↦ h.2 ⟨yes,h.1.2⟩⟩,h.1.2⟩,
    fun h ↦ ⟨⟨h.1.1,h.2⟩,fun yes ↦ h.1.2 yes.1⟩⟩

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
