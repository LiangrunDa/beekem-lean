module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusLaw
public import Proofs.BeeKEM.Security.FocusFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

namespace Family

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path Wide Wide.Select

variable {P : Nat → Suite} {bits m q h L : Nat → Nat}
    {T : Interval.Offsets.Grid m L} {A : Derived.Actors P bits m q}

def series (T : Interval.Offsets.Grid m L) (q : Nat → Nat) :
    Focus.Series m q L (fun _ ↦ 1) := fun z k ↦ Focus.select ((T z k).menu (q z)) k

theorem sound (T : Interval.Offsets.Grid m L) (q : Nat → Nat) (z k : Nat) (_ : 1 ≤ k) :
    Focus.Sound (series T q z k) := Focus.select_sound _ _

structure Allowed (T : Interval.Offsets.Grid m L) (A : Derived.Actors P bits m q) : Prop where
  limit : ∀ z tag, Game.QueryBound (A z tag) (q z + 1)
  behavior : ∀ z k, 1 ≤ k → ∀ tag, ∃ use, Restricted (T z k) use (A z tag)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

theorem Allowed.protect (ok : Allowed T A) :
    Focus.Protected (series T q) hh K e S f A := by
  intro z k pos
  choose access localRule using ok.behavior z k pos
  exact safe (hh z) (K z) (e z) (f z) (S z) (access := access) localRule k

theorem Allowed.protect_raw {B : Actors P bits m} (ok : Allowed (q := q) T (fun z _ ↦ B z)) :
    Focus.Protected (series T q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ B z) :=
  ok.protect hh K e S _

theorem Allowed.protect_flex (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK) (ok : Allowed T A) :
    Focus.Protected (series T q) hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A :=
  ok.protect hh K e S _

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
