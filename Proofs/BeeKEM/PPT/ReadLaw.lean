module

public import Proofs.BeeKEM.PPT.Correct

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret Oracle Oracle.RandomBits
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

private theorem read_accept {A : Nat → Type} {Y : Type} [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y] {f : Reader}
    (a : Unary.Tests A) (z : Nat) (ν : Measure Y) [IsProbabilityMeasure ν]
    (g : Bool → A z → Y → Bool) (b : Bool) (encode : Y → Word)
    (ok : ∀ y t, f ((z, encode y), List.ofFn t) = (a z).run (g b) (t, y)) :
    ((IdealSecret.uniform (a z).width).prod ν).real {x | (a z).run (g b) x = true} =
      (((ν.toPMF.map encode).bind (readTest (width a) f z)) true).toReal := by
  rw [challenge_first (a z) ν g b]
  simp only [PMF.bind_map, readTest, toss, PMF.map_comp, Function.comp_def, ok, width]

variable {P : Nat → Suite} {bits : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]

section Key

variable [∀ z, MeasurableSingletonClass (P z).DK]

theorem key_accept {S : Setup P bits} {E : KeyEncoding P} {a : KeyTests P} {f : Reader}
    (ok : KeyCorrect E a f) (z : Nat) (b : Bool) :
    ((IdealSecret.uniform (a z).width).prod
      (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys)).real
      {x | (a z).run (fun c y ↦ (c (OneKey.Meter.challenge b y)).value) x = true} =
      (((keyLaw S E b z).bind (readTest (width a) f z)) true).toReal := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact read_accept (f := f) a z (((S.S z).pairs.prod (S.S z).pairs).prod (S.S z).keys)
    (fun d c y ↦ (c (OneKey.Meter.challenge d y)).value) b
    (fun y ↦ E z (OneKey.Meter.challenge b y))
    (fun y t ↦ ok z (OneKey.Meter.challenge b y) t)

theorem key_small {S : Setup P bits} {E : KeyEncoding P} {a : KeyTests P} {f : Reader}
    (ok : KeyCorrect E a f)
    (h : GameSmall (fun b z ↦ (keyLaw S E b z).bind (readTest (width a) f z))) :
    KeySmall S a := by
  unfold KeySmall keyGap Program.gap Atomic.gap
  unfold GameSmall at h
  convert h using 1
  funext z
  rw [key_accept (S := S) ok z true, key_accept (S := S) ok z false]

end Key

theorem root_accept {S : Setup P bits} {E : RootEncoding P bits} {a : OutputTests P bits}
    {f : Reader} (ok : RootCorrect E a f) (z : Nat) (b : Bool) :
    ((IdealSecret.uniform (a z).width).prod
      ((S.S z).pairs.prod (IdealSecret.uniform (bits z)))).real
      {x | (a z).run (fun c y ↦ (c y.1.1 (if b then S.e z y.1.2 else y.2)).value) x = true} =
      (((rootLaw S E b z).bind (readTest (width a) f z)) true).toReal := by
  have : Countable (P z).SK := (S.e z).injective.countable
  exact read_accept (f := f) a z ((S.S z).pairs.prod (IdealSecret.uniform (bits z)))
    (fun d c y ↦ (c y.1.1 (if d then S.e z y.1.2 else y.2)).value) b
    (fun y ↦ E z y.1.1 (if b then S.e z y.1.2 else y.2))
    (fun y t ↦ ok z y.1.1 (if b then S.e z y.1.2 else y.2) t)

theorem root_small {S : Setup P bits} {E : RootEncoding P bits} {a : OutputTests P bits}
    {f : Reader} (ok : RootCorrect E a f)
    (h : GameSmall (fun b z ↦ (rootLaw S E b z).bind (readTest (width a) f z))) :
    RootSmall S a := by
  unfold RootSmall outputGap Program.gap Atomic.gap
  unfold GameSmall at h
  convert h using 1
  funext z
  rw [root_accept (S := S) ok z true, root_accept (S := S) ok z false]

end Proofs.BeeKEM.Security.PPT
