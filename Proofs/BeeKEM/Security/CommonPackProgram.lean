module

public import Proofs.BeeKEM.Security.CommonPackComponents

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

variable (J : Design m q k L M) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n)

def original (e : P.SK ↪ Bits n) (A : Player P n m) (i : Fin B) :
    Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe pool w vs a :=
      run R (active J hh (plain e) fill (fun _ ↦ A) pad) j b i
        ⟨pool, w, Derived.tags w.1.1.1, vs, a⟩ }

def exported (enc : P.DK → Bits n) (A : Derived.Tagged P n m q) (i : Fin B) :
    Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    fill := fill
    observe pool w aux vs d :=
      run R (active J hh (derived enc) fill A pad) j b i
        ⟨pool, w, Function.update (Derived.tags w.1.1.1) j aux, vs, enc ∘ d⟩ }

variable (j : Slot q) (b : Bool)

theorem aligned {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active J hh (plain e) fill (fun _ ↦ A) pad)) (i : Fin B) :
    (original J R hh fill pad e A i j b).Aligned :=
  Components.aligned (cell J) k R hh fill pad j b ok i

theorem original_count {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active J hh (plain e) fill (fun _ ↦ A) pad))
    (c : Nat) (w : Plain.Trial P n m q h) (clean : Agrees w.1.1.1.2.1.1.1) :
    ∑ i, bit ((original J R hh fill pad e A i j b).run c w) =
      ∑ r, bit ((J.mask r).row j && (rawSet J hh e fill A pad r j b).run c w) :=
  Components.original_count (cell J) k R hh fill pad j b ok c w clean

theorem exported_count {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    (ok : Conforms R (active J hh (derived enc) fill A pad))
    (c : Nat) (w : FlexTrial P n m q h) (clean : Agrees w.1.1.1.2.1.1.1) :
    ∑ i, bit ((exported J R hh fill pad enc A i j b).run c w) =
      ∑ r, bit ((J.mask r).row j && (flexSet J hh enc fill A pad r j b).run c w) :=
  Components.exported_count (cell J) k R hh fill pad j b ok c w clean

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
