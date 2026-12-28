module

public import Proofs.BeeKEM.Security.CommonPackSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

namespace Components

def active (J : Fin L → Component m q) (k : Nat) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) : Test P n m q h L :=
  fun j b r v ↦
    (J r).mask.row j && Common.observe (J r) hh g fill k pad j b v.pool v.side
      (A v.tags) v.frames v.keys

theorem active_aligned (J : Fin L → Component m q) (k : Nat) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n) :
    Aligned (active J k hh (plain e) fill A pad) := by
  intro j b i pool side tags l vs us a d foc early except
  by_cases g : (J i).mask.row j = true
  · have eq := Common.aligned (J i) hh e fill k (A tags) pad j b
      l pool side vs us a d foc early except
    simpa only [Common.rawCells,g,ite_true,active,Bool.true_and,Public.Layer.Paired] using eq
  · simp only [active,Bool.eq_false_iff.mpr g,Bool.false_and,Public.Layer.Paired,or_self,and_self]

variable (J : Fin L → Component m q) (k : Nat) (R : Decoder P n m q h L B)
    (hh : 0 < h) (fill : P.SK) (pad : Bits n)

def original (e : P.SK ↪ Bits n) (A : Player P n m) (i : Fin B) :
    Raw.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe pool w vs a :=
      run R (active J k hh (plain e) fill (fun _ ↦ A) pad) j b i
        ⟨pool, w, Derived.tags w.1.1.1, vs, a⟩ }

def exported (enc : P.DK → Bits n) (A : Derived.Tagged P n m q) (i : Fin B) :
    Flex.Cells P (Plain.Reserve P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    fill := fill
    observe pool w aux vs d :=
      run R (active J k hh (derived enc) fill A pad) j b i
        ⟨pool, w, Function.update (Derived.tags w.1.1.1) j aux, vs, enc ∘ d⟩ }

variable (j : Slot q) (b : Bool)

theorem aligned {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active J k hh (plain e) fill (fun _ ↦ A) pad)) (i : Fin B) :
    (original J k R hh fill pad e A i j b).Aligned := by
  intro l pool w vs us a d foc before except
  exact ok.aligned (active_aligned J k hh e fill _ pad) j b i pool w _ l vs us a d foc before except

theorem original_count {e : P.SK ↪ Bits n} {A : Player P n m}
    (ok : Conforms R (active J k hh (plain e) fill (fun _ ↦ A) pad))
    (c : Nat) (w : Plain.Trial P n m q h) (clean : Agrees w.1.1.1.2.1.1.1) :
    ∑ i, bit ((original J k R hh fill pad e A i j b).run c w) =
      ∑ r, bit ((J r).mask.row j && (Common.rawCells (J r) hh e fill k A pad j b).run c w) := by
  let v := Input.mk w.1.2 w.1.1.1.2 (Derived.tags w.1.1.1.2.1.1.1)
    (Batch.Path.frames fill w.1.1.1.1.1.2 (Batch.Pool.place fill w.1.2 w.1.1.2) c)
    (fun l ↦ if l.val < c then w.2 l else e (w.1.1.2 l).1.2)
  refine (ok.complete.total j b v clean).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases g : (J r).mask.row j <;>
    simp only [active,Raw.Delivery.run,Common.rawCells,g,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
  rfl

theorem exported_count {enc : P.DK → Bits n} {A : Derived.Tagged P n m q}
    (ok : Conforms R (active J k hh (derived enc) fill A pad))
    (c : Nat) (w : FlexTrial P n m q h) (clean : Agrees w.1.1.1.2.1.1.1) :
    ∑ i, bit ((exported J k R hh fill pad enc A i j b).run c w) =
      ∑ r, bit ((J r).mask.row j && (Common.flexCells (J r) hh enc fill k A pad j b).run c w) := by
  let v := Input.mk w.1.2 w.1.1.1.2
    (Function.update (Derived.tags w.1.1.1.2.1.1.1) j w.1.1.1.1.1.1)
    (Batch.Path.frames fill w.1.1.1.1.1.2 (Batch.Pool.place fill w.1.2 w.1.1.2) c)
    (enc ∘ (fun l ↦ if l.val < c then w.2 l else P.share w.1.1.1.1.1.1 (w.1.1.2 l).1.2))
  refine (ok.complete.total j b v clean).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases g : (J r).mask.row j <;>
    simp only [active,Flex.Delivery.run,Common.flexCells,g,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
  rfl

end Components

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
