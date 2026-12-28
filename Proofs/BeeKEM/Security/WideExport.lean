module

public import Proofs.BeeKEM.Security.WideLinear
public import Proofs.BeeKEM.Security.LiveDerivedTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Tagged (P : Suite) (n m q : Nat) := (Slot q → P.PK) → Player P n m

def tags (x : Draw P m q h) (i : Slot q) : P.PK := (x.2 i).1.1

def output (enc : P.DK → Bits n) (x : Draw P m q h) (i : Slot q) : Bits n :=
  enc (P.share (tags x i) (root x i).2)

def transform (enc : P.DK → Bits n) (decode : Bits n → P.SK) : Transform (Draw P m q h) n :=
  fun x op z ↦ enc (P.share (tags x (Repeated.slot q op)) (decode z))

theorem transform_eq (enc : P.DK → Bits n) {e : P.SK ↪ Bits n} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (x : Draw P m q h) (op : Nat) (s : P.SK) :
    transform enc decode x op (e s) =
      enc (P.share (tags x (Repeated.slot q op)) s) := by
  rw [transform, parse s]

theorem agree (enc : P.DK → Bits n) {e : P.SK ↪ Bits n} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (x : Draw P m q h) (op : Nat)
    {key : P.SK} (recovered : key = (root x (Repeated.slot q op)).2) :
    transform enc decode x op (e key) = output enc x (Repeated.slot q op) := by
  rw [transform_eq enc parse, recovered]
  rfl

variable (enc : P.DK → Bits n) (K : Keys P) (i : Slot q) (x : Sample P n m q h)

theorem tags_eq :
    Function.update (tags x.1.1.2.1.1) i x.1.1.1.1.1 = tags (world K i x) := by
  funext s
  by_cases eq : s = i
  · subst s
    rw [Function.update_self, tags, row_now]
  · rw [Function.update_of_ne eq, tags, tags, row_else K i x eq]

theorem output_now :
    output enc (world K i x) i = enc (P.share x.1.1.1.1.1 x.1.1.1.1.2.2) := by
  rw [output, tags, root, row_now]

theorem output_else {s : Slot q} (ne : s ≠ i) :
    output enc (world K i x) s = output enc x.1.1.2.1.1 s := by
  rw [output, tags, root, row_else K i x ne]
  rfl

theorem updated_eq :
    Function.update (output enc x.1.1.2.1.1) i (enc (P.share x.1.1.1.1.1 x.1.1.1.1.2.2)) =
      output enc (world K i x) := by
  funext s
  by_cases eq : s = i
  · subst s
    rw [Function.update_self, output_now]
  · rw [Function.update_of_ne eq, output_else enc K i x eq]

end Proofs.BeeKEM.Security.Live.Wide.Derived
