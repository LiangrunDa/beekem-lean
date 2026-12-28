module

public import Proofs.BeeKEM.Security.PhaseRandomFamily
public import Proofs.BeeKEM.Security.CommonAutoTestBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Randomize

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common Wide.Select.Common.Route
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto
open Wide.Select.Lottery.Retry (mean)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits : Nat → Nat}

variable {m q h N B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual (magnitude)
open Lottery (small_add)
variable {L w : Nat → Nat}

section Shape

def Aligned (D : Nat → Original P bits m q h L) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  ∀ i b z k j c, (D i b z k j c).Aligned ∧ (D i b z k j c).encode = e z

theorem shape {D : Nat → Original P bits m q h L} (yes : Aligned D e)
    (b : Bool) (z k : Nat) (j : Fin (product w L z * Wide.budget q z)) (c : Bool) :
    (raw w D b z k j c).Aligned ∧ (raw w D b z k j c).encode = e z := by
  obtain ⟨i,t,eq⟩ := collect_apply (fun i : Fin (w z) ↦ D i.val b z k) j
  rw [raw,eq]
  exact yes i.val b z k t c

end Shape

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : ∀ z, Sources (P z) Unit}
variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
include v pm pq ph

theorem raw_small {D : Nat → Original P bits m q h L}
    (G : OriginalGames m q h (product w L) S e) (ok : Aligned D e) (b : Bool)
    (fit : G.Runs (raw w D b)) : UniformSmall (magnitude (rawTerm (raw w D) S b)) := by
  have test := OriginalGames.small v pm pq ph G fit
    (fun z k _ j c ↦ (shape ok b z k j c).1)
    (fun z k _ j c ↦ (shape ok b z k j c).2)
  exact small_add (small_add test.keys test.cipher) test.final

theorem flex_small {D : Nat → Derived P bits m q h L}
    {enc : ∀ z, (P z).DK → Bits (bits z)}
    (G : DerivedGames m q h S enc) (b : Bool)
    (fit : G.Runs (L := product w L) (flex w D b)) :
    UniformSmall (magnitude (flexTerm (flex w D) S b)) := by
  have test := DerivedGames.small v pm pq ph G fit
  exact small_add test.keys test.cipher

end Proofs.BeeKEM.Security.Live.Phase.Randomize
