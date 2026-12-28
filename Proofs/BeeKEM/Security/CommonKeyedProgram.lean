module

public import Proofs.BeeKEM.Security.CommonKeyedSearch
public import Proofs.BeeKEM.Security.CommonVisibleRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

abbrev Panels (P : Suite) (m q h L : Nat) :=
  Fin L → (Slot q → P.PK) → Table P m q h → Component m q

def read (N : Mask m q) : Route.Visible.Original P m q h (Table P m q h) :=
  fun keys j pool x a ↦ Sum.elim (table x) (Sum.elim pool keys) (fromSlot N j a)

def send (N : Mask m q) : Route.Visible.Tagged P m q h ((Slot q → P.PK) × Table P m q h) :=
  fun keys j pool x aux ↦ (Function.update (Derived.tags x) j aux,read N keys j pool x)

variable (W : Fin L → Mask m q) (C : Panels P m q h L)

def active (k : Nat) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (A : Derived.Tagged P n m q) (pad : Bits n) : Test P n m q h L :=
  fun j b r v ↦
    let c := C r v.tags (view (W r) j v)
    if c.mask.row j then Common.observe c hh g fill k pad j b v.pool v.side
      (A v.tags) v.frames v.keys else false

theorem active_aligned (k : Nat) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) :
    Aligned (active W C k hh (plain e) fill A pad) := by
  intro j b r pool w tags l vs us a d foc early except
  exact Route.Visible.aligned (C r tags) (read (W r)) hh e fill k (A tags) pad j b
    l pool w vs us a d foc early except

variable (k : Nat) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n)

def original (e : P.SK ↪ Bits n) (A : Player P n m) (i : Fin B) :
    Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe pool w vs a :=
      Pack.run R (active W C k hh (plain e) fill (fun _ ↦ A) pad) j b i
        ⟨pool, w, Derived.tags w.1.1.1, vs, a⟩ }

def exported (enc : P.DK → Bits n) (A : Derived.Tagged P n m q) (i : Fin B) :
    Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    fill := fill
    observe pool w aux vs d :=
      Pack.run R (active W C k hh (derived enc) fill A pad) j b i
        ⟨pool, w, Function.update (Derived.tags w.1.1.1) j aux, vs, enc ∘ d⟩ }

variable (j : Slot q) (b : Bool)

theorem aligned {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active W C k hh (plain e) fill (fun _ ↦ A) pad)) (i : Fin B) :
    (original W C k R hh fill pad e A i j b).Aligned := by
  intro l pool w vs us a d foc before except
  exact ok.aligned (active_aligned W C k hh e fill _ pad) j b i pool w _ l vs us a d foc before except

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
