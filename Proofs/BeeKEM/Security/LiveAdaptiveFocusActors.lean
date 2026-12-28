module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

namespace Family

open Wide Wide.Select

variable {P : Nat → Suite} {bits m p r : Nat → Nat}

def positions (m : Nat → Nat) (atRank : ∀ z, All.People (m z)) :
    Interval.Offsets.Grid (All.count m) (fun _ ↦ 1) :=
  fun z _ ↦ single 0 (m z) (atRank z).val

def ordinal (m : Nat) (j : All.People m) :
    Fin (0 :: All.second m :: All.guests m).length :=
  ⟨j.val, by rw [All.roster, List.length_finRange]; exact j.isLt⟩

theorem selectedAt (m : Nat) (j : All.People m) :
    (0 :: All.second m :: All.guests m)[(ordinal m j).val] = j := by
  simp only [ordinal, Fin.val_mk, All.roster, List.getElem_finRange]
  exact Fin.ext rfl

variable (P : Nat → Suite) (bits m p r : Nat → Nat) (atRank : ∀ z, All.People (m z))

def tagged (watch : ∀ z, (Wide.Slot (Broadcast.Family.budget m p r z) → (P z).PK) → Watch)
    (vote : ∀ z, (Wide.Slot (Broadcast.Family.budget m p r z) → (P z).PK) → Bits (bits z) → Bool) :
    Derived.Actors P bits (All.count m) (Broadcast.Family.budget m p r) :=
  fun z tag ↦ contest 0 (All.second (m z)) (All.guests (m z))
    (p z) (r z) (watch z tag) (atRank z).val (vote z tag)

def plain (watch : Nat → Watch) (vote : ∀ z, Bits (bits z) → Bool) :
    Actors P bits (All.count m) :=
  fun z ↦ contest 0 (All.second (m z)) (All.guests (m z))
    (p z) (r z) (watch z) (atRank z).val (vote z)

theorem allowed_tagged (watch vote) :
    Allowed (positions m atRank) (tagged P bits m p r atRank watch vote) := by
  constructor
  · intro z tag
    have bounded := contest_bound (P := P z) 0 (All.second (m z)) (All.guests (m z))
      (p z) (r z) (watch z tag) (atRank z).val (vote z tag)
    rw [All.size] at bounded
    exact bounded
  · intro z _ _ tag
    have covered := contest_restricted (P := P z) (p z) (r z) (watch z tag)
      (All.distinct (m z)) (ordinal (m z) (atRank z)) (vote z tag)
    rw [selectedAt, All.size] at covered
    exact ⟨selected (focus (atRank z)), covered⟩

theorem allowed_plain (watch vote) :
    Allowed (q := Broadcast.Family.budget m p r) (positions m atRank)
      (fun z _ ↦ plain P bits m p r atRank watch vote z) :=
  allowed_tagged P bits m p r atRank (fun z _ ↦ watch z) (fun z _ ↦ vote z)

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
