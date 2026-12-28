module

public import Proofs.BeeKEM.Security.SelectCostEngine
public import Proofs.BeeKEM.Security.SelectPrograms
public import Proofs.BeeKEM.Security.SelectPartitionCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open Cost (Tick)
open IdealSecret

variable {P : Suite} {n m q h L p : Nat}
    (F : Plan m q L) (cls : Classifier F.part) (hh : 0 < h)
    (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (fill : P.SK) (k : Nat)
    (A : Player P n m) (B : Derived.Tagged P n m q) (pad : Bits n)
    (i : Slot q) (r : Fin L) (j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P)

def runRaw (d : Fin h → Bits n) : Tick Bool :=
  perform F cls hh (plain e) fill k (fun _ ↦ A) pad i r j b pool w (Derived.tags w.1.1.1 j) vs d

theorem runRaw_value (d : Fin h → Bits n) :
    (runRaw F cls hh e fill k A pad i r j b pool w vs d).value =
      (rawCells F hh e fill k A pad i r j b).observe pool w vs d :=
  perform_value F cls hh (plain e) fill k (fun _ ↦ A) pad i r j b pool w _ vs d

def rawCode : RawGroups.Code (rawCells F hh e fill k A pad) :=
  fun i r j b ↦ {
    run := runRaw F cls hh e fill k A pad i r j b
    correct := runRaw_value F cls hh e fill k A pad i r j b }

theorem rawLimited (limit : cls.Within p) (queries : Game.QueryBound A (q+1)) :
    Raw.Machine.Limited (rawCode F cls hh e fill k A pad i r) (bound q h (count m q h) p) := by
  intro j b pool w vs d
  exact perform_steps F cls hh (plain e) fill k (fun _ ↦ A) pad i r j b pool w
    (Derived.tags w.1.1.1 j) vs d limit (fun _ ↦ queries)

theorem rawDecode (limit : cls.Within p) (queries : Game.QueryBound A (q+1)) :
    Raw.Machine.Limited (RawGroups.decode (rawCode F cls hh e fill k A pad))
      (bound q h (count m q h) p + 10) :=
  RawGroups.decode_steps (fun i r ↦ rawLimited F cls hh e fill k A pad i r limit queries)

def runFlex (d : Fin h → P.DK) : Tick Bool :=
  perform F cls hh (derived enc) fill k B pad i r j b pool w aux vs (enc ∘ d)

theorem runFlex_value (d : Fin h → P.DK) :
    (runFlex F cls hh enc fill k B pad i r j b pool w aux vs d).value =
      (flexCells F hh enc fill k B pad i r j b).observe pool w aux vs d :=
  perform_value F cls hh (derived enc) fill k B pad i r j b pool w aux vs (enc ∘ d)

def flexCode : FlexGroups.Code (flexCells F hh enc fill k B pad) :=
  fun i r j b ↦ {
    run := runFlex F cls hh enc fill k B pad i r j b
    correct := runFlex_value F cls hh enc fill k B pad i r j b }

theorem flexLimited (limit : cls.Within p) (queries : ∀ t, Game.QueryBound (B t) (q+1)) :
    Flex.Machine.Limited (flexCode F cls hh enc fill k B pad i r) (bound q h (count m q h) p) := by
  intro j b pool w aux vs d
  exact perform_steps F cls hh (derived enc) fill k B pad i r j b pool w aux vs (enc ∘ d)
    limit queries

theorem flexDecode (limit : cls.Within p) (queries : ∀ t, Game.QueryBound (B t) (q+1)) :
    Flex.Machine.Limited (FlexGroups.decode (flexCode F cls hh enc fill k B pad))
      (bound q h (count m q h) p + 10) :=
  FlexGroups.decode_steps (fun i r ↦ flexLimited F cls hh enc fill k B pad i r limit queries)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
