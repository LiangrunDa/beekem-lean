module

public import Proofs.BeeKEM.Security.SelectCostProgram
public import Proofs.BeeKEM.Security.SelectFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter

open IdealSecret

variable {P : Nat → Suite} {bits m q h L p unit : Nat → Nat}

abbrev Classifiers (F : Strategies m q L) := ∀ z k, Classifier (F z k).part

def Bounded {F : Strategies m q L} (cls : Classifiers F) (p : Nat → Nat) :=
  ∀ z k, 1 ≤ k → (cls z k).Within (p z)

abbrev work (m q h p : Nat → Nat) := fun z ↦ bound (q z) (h z) (sizes m q h z) (p z)

theorem work_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pp : PolyBound p) :
    PolyBound (work m q h p) :=
  bound_poly pq ph (sizes_poly pm pq ph) pp

variable (F : Strategies m q L) (cls : Classifiers F) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (B : Derived.Actors P bits m q)
    (pad : ∀ z, Bits (bits z))

def rawDevices : RawGroups.Devices (rawPlans F hh e fill A pad) :=
  fun z k ↦ rawCode (F z k) (cls z k) (hh z) (e z) (fill z) k (A z) (pad z)

def flexDevices : FlexGroups.Devices (flexPlans F hh enc fill B pad) :=
  fun z k ↦ flexCode (F z k) (cls z k) (hh z) (enc z) (fill z) k (B z) (pad z)

def installed := FlexGroups.install (flexDevices F cls hh enc fill B pad)

variable {F cls hh e enc fill A B pad}

theorem rawBounded (limit : Bounded cls p) (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    RawGroups.Bounded (rawDevices F cls hh e fill A pad) (work m q h p) :=
  fun z k pos i r ↦ rawLimited _ _ _ _ _ _ _ _ i r (limit z k pos) (queries z)

theorem flexBounded (limit : Bounded cls p) (queries : ∀ z t, Game.QueryBound (B z t) (q z + 1)) :
    FlexGroups.Bounded (flexDevices F cls hh enc fill B pad) (work m q h p) :=
  fun z k pos i r ↦ flexLimited _ _ _ _ _ _ _ _ i r (limit z k pos) (queries z)

theorem rawCost (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound unit) (limit : Bounded cls p)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    RawGroups.TimedH (rawDevices F cls hh e fill A pad) unit ∧
    RawGroups.TimedE (rawDevices F cls hh e fill A pad) unit ∧
    RawGroups.TimedO (rawDevices F cls hh e fill A pad) unit :=
  RawGroups.timed ph (sizes_poly pm pq ph) (work_poly pm pq ph pp) pu (rawBounded limit queries)

theorem flexCost (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pp : PolyBound p) (pu : PolyBound unit) (limit : Bounded cls p)
    (queries : ∀ z t, Game.QueryBound (B z t) (q z + 1)) :
    Flex.Machine.TimedH (installed F cls hh enc fill B pad) unit ∧
    Flex.Machine.TimedE (installed F cls hh enc fill B pad) unit :=
  FlexGroups.timed ph (sizes_poly pm pq ph) (work_poly pm pq ph pp) pu (flexBounded limit queries)

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter
