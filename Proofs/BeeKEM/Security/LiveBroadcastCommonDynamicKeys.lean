module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamicTags

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

namespace Picker

open MeasureTheory SingleChallenge Proofs.BeeKEM.Security.Batch.Path
open Cost (Tick)

variable {m q h limit : Nat}

def byKey (u : User m) (bucket : P.PK → Tick (Fin (limit+1))) : Selector P m limit :=
  fun pk ↦
    let j := bucket (pk u)
    ⟨j.value,j.steps+1⟩

def byTag (m : Nat) (i : Wide.Slot q) (bucket : P.PK → Tick (Fin (limit+1)))
    (tag : Wide.Slot q → P.PK) : Selector P m limit :=
  fun _ ↦
    let j := bucket (tag i)
    ⟨j.value,j.steps+1⟩

variable [MeasurableSpace P.PK]
    [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem bucket_mass {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {ν : Measure (P.PK × V)} {read : Ω → P.PK × V}
    (project : MeasurePreserving read μ ν) (bucket : P.PK → Tick (Fin (limit+1)))
    (i : Fin (limit+1)) :
    μ.real {x | (bucket (read x).1).value = i} = ν.real {y | (bucket y.1).value = i} := by
  let keys := {z | (bucket z).value = i}
  have event : MeasurableSet {y : P.PK × V | (bucket y.1).value = i} :=
    (Set.to_countable keys).measurableSet.preimage measurable_fst
  exact project.measureReal_preimage event.nullMeasurableSet

variable [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {n : Nat} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits (n+1)) (S : Sources P Unit)
    (bucket : P.PK → Tick (Fin (limit+1))) (j : Fin (limit+1))

theorem key_mass (q : Nat) (u : User m) :
    let D := generate m q h hh K e
    (draws S m q h).real {x | choice (byKey u bucket) (D.initial x) = j} =
      S.pairs.real {z | (bucket z.1).value = j} :=
  bucket_mass (name_preserving S (m := m) (q := q) (h := h) (Wide.init u)) bucket j

theorem tag_mass (m : Nat) (i : Wide.Slot q) :
    let D := generate m q h hh K e
    (draws S m q h).real {x | choice (byTag m i bucket (Derived.tags x)) (D.initial x) = j} =
      S.root.real {z | (bucket z.1).value = j} := by
  have first : MeasurePreserving Prod.fst (rowLaw S m q h) S.root := measurePreserving_fst
  exact bucket_mass (first.comp (row_preserving S m h i)) bucket j

variable {a b : User m} {xs : List (User m)} (k r : Nat) (watch : Fin (limit+1) → Watch)
    (good : (a :: b :: xs).Nodup) (room : Broadcast.capacity xs.length limit r + 1 ≤ q+1)
    (pos : 0 < k) (le : k ≤ r) (requested : User m → Bool)

include good room pos le

theorem key_group (u : User m) :
    let D := generate m q h hh K e
    let A := (program a b xs n r (byKey u bucket) watch (fun _ ↦ true)).player (q+1)
    (law (draws S m q h) (uniform (n+1))).real {ω |
      (bucket (D.initial ω.1 u)).value = j ∧ GroupEvent a b xs j.val k requested
        (D.controller.source.game.run A k (fun _ ↦ false) ω)} =
      S.pairs.real {z | (bucket z.1).value = j} * (1/2)^(xs.length+2) := by
  let D := generate m q h hh K e
  have answer := branch (byKey u bucket) watch (fun _ ↦ true) D Data.unchanged k r
    (fun _ ↦ false) good room (fun _ ↦ rfl) pos le (draws S m q h) requested j
  rw [D.original, show (draws S m q h).real {x | choice (byKey u bucket) (D.initial x) = j} = _
    from key_mass hh K e S bucket j q u] at answer
  exact answer

theorem tag_group (i : Wide.Slot q) (enc : P.DK → Bits (n+1)) (decode : Bits (n+1) → P.SK) :
    let D := generate m q h hh K e
    let A := fun tag ↦ (program a b xs n r (byTag m i bucket tag) watch (fun _ ↦ true)).player (q+1)
    (law (draws S m q h) (uniform (n+1))).real {ω |
      (bucket (Derived.tags ω.1 i)).value = j ∧ GroupEvent a b xs j.val k requested
        ((D.derived (Derived.transform enc decode)).game.run
          (A (Derived.tags ω.1)) k (fun _ ↦ false) ω)} =
      S.root.real {z | (bucket z.1).value = j} * (1/2)^(xs.length+2) := by
  let D := generate m q h hh K e
  let which := fun x : Draw P m q h ↦ byTag m i bucket (Derived.tags x)
  have answer := dependent_branch which watch (fun _ ↦ true) D (Derived.transform enc decode)
    k r (fun _ ↦ false) good room (fun _ ↦ rfl) pos le (draws S m q h) requested j
  rw [show (draws S m q h).real {x | choice (which x) (D.initial x) = j} = _
    from tag_mass hh K e S bucket j m i] at answer
  exact answer

end Picker
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Dynamic
