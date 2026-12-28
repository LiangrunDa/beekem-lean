module

public import Proofs.BeeKEM.Security.SelectLevelsNamesRenewed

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

open Registration

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

open Shapes (Patterns renewed matchesBook)

variable {B : Nat → Nat}

section
variable (T : FlexCase P bits m q) (C : Patterns q)

theorem flex_renewed (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flexShapes pq S T (Shapes.closed m C)))
    (yes : flexSupports hh S T (renewed T.d C)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_regular_shapes pm pq room ok T (Shapes.closed m C) secure
    (fun z k pos le b t ↦ Shapes.renewed_iff.mp (yes z k pos le b t))

theorem flex_patterns (pb : PolyBound B) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ flexShapes pq S T (Shapes.book pm pb C)))
    (yes : flexSupports hh S T (matchesBook T.d C B)) :
    UniformSmall (flexKI S hh T.player) :=
  flex_regular_shapes pm pq room ok T (Shapes.book pm pb C) secure
    (fun z k pos le b t ↦ Shapes.enough pm pb (yes z k pos le b t))

end

section
variable (A : RawCase P bits m q) (C : Patterns q)

theorem raw_renewed (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ rawShapes pq S A (Shapes.closed m C)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (shapesRoot pq S A (Shapes.closed m C)))
    (yes : rawSupports hh S A (renewed A.d C)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_regular_shapes pm pq room ok A (Shapes.closed m C) secure extra
    (fun z k pos le b t ↦ Shapes.renewed_iff.mp (yes z k pos le b t))

theorem raw_patterns (pb : PolyBound B) (secure : WithRegistration S q reveal
    (fun _ : Unit ↦ rawShapes pq S A (Shapes.book pm pb C)))
    (extra : RandomBits.Unary.Root S.S S.T q S.e (shapesRoot pq S A (Shapes.book pm pb C)))
    (yes : rawSupports hh S A (matchesBook A.d C B)) :
    UniformSmall (rawKI S hh A.player q) :=
  raw_regular_shapes pm pq room ok A (Shapes.book pm pb C) secure extra
    (fun z k pos le b t ↦ Shapes.enough pm pb (yes z k pos le b t))

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
