module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixApart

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

variable {H : Nat → Nat}

namespace Library

noncomputable def pair (D : Library m q) (pm : PolyBound m) (pH : PolyBound H) : Library m q where
  size z := D.size z * D.size z * FilterBook.count (m z) (H z)
  poly := (D.poly.mul D.poly).mul (FilterBook.count_poly pm pH)
  entry z := Storage.pairs (D.entry z) (H z)

noncomputable def masks (m : Nat → Nat) (pq : PolyBound q) (pL : PolyBound L) : Library m q where
  size z := FilterBook.count (q z) (L z)+2
  poly := (FilterBook.count_poly pq pL).add (PolyBound.const 2)
  entry z := Storage.stock (m z) (q z) (L z)

end Library

def apart (R : Nat) (L H : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ Storage.Apart R (L z) (H z) k (d z).2.2.1 t

theorem apart_rem (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    (pH : PolyBound H) (R : Nat) (d : Target.Selectors m q) :
    Remainder d (apart R L H d) :=
  ((Library.masks m pq pL).pair pm pH).constant pm pq R d

variable {R z k : Nat} {d : Target.Selectors m q} {t : Transcript (User (m z))}

theorem apart_bounds (a : apart R L H d z k t) (pos : 0 < H z) (log : Timing.Actual t.dag t.log) :
    crowded R d z k t ∧ Separation.excess d L z k t ∧
      R < (Storage.keepers (d z).2.2.1 t).card := by
  have many := a.2.many pos
  exact ⟨⟨a.1,many.1⟩,⟨a.1,a.2.price pos log a.1⟩,many.2⟩

theorem apart_delete (a : apart R L H d z k t) (pos : 0 < H z) (log : Timing.Actual t.dag t.log)
    (s : Finset (User (m z))) (few : s.card ≤ R) :
    let i := (d z).2.2.1
    L z < Storage.afterFee s k i t ∧
      (Storage.payers k i t ∩ Storage.keepers i t ⊆ s →
        H z < Separator.fee (Storage.payers k i t \ s) (Storage.keepers i t \ s)) :=
  ⟨a.2.rows pos log a.1 few,a.2.names few⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
