module

public import Proofs.BeeKEM.Security.CommonRoutePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

section Counting

variable {W : Type} [Countable W] {N : Nat}
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]

theorem rawCount : Countable (Raw.Sample P W n h N) := inferInstance
theorem flexCount : Countable (Flex.Sample P W n h N) := inferInstance

end Counting

section Singletons

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable {W : Type} [MeasurableSpace W] [MeasurableSingletonClass W] {N : Nat}
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem rawMeas : MeasurableSingletonClass (Raw.Sample P W n h N) := inferInstance
theorem flexMeas : MeasurableSingletonClass (Flex.Sample P W n h N) := inferInstance

end Singletons

variable [Countable X]
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable (R : Branch P m q h X) (F : X → Component m q)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (j : Slot q) (b : Bool)

theorem evaluate {Y : Type} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
    (s : Nat) (S : Sources P Unit) (μ : Measure Y)
    (left : Y → X) (d : X → Y → Plain.Reserve P n m q h) (test : Y → Bool)
    (law : ∀ i, MeasurePreserving (d i) μ (Plain.reserve S n m q h))
    (same : ∀ i, (F i).mask.row j = true → ∀ w, left w = i ↔ R (d i w).1.1.1 = i)
    (sim : ∀ w, let G := F (left w)
      test w = if G.mask.row j then full G hh g fill k A pad s b (d (left w) w) else false) :
    μ.real {w | test w = true} =
      (Plain.reserve S n m q h).real (kept R F hh g fill k A pad j s b) := by
  apply congrArg ENNReal.toReal
  refine route left (fun w : Plain.Reserve P n m q h ↦ R w.1.1.1) (fun i ↦ (F i).mask.row j = true)
    _ _ d (fun i _ ↦ law i) same ?_ (fun _ h ↦ h.1) ?_
  · intro y hy
    change test y = true at hy
    by_contra off
    rw [sim, ite_eq_right off] at hy
    contradiction
  · intro i active w eq
    have next := (same i active w).mp eq
    change test w = true ↔ (live R F j (d i w) ∧ run R F hh g fill k A pad s b (d i w) = true)
    simp only [sim, eq, live, run, next, active, ↓reduceIte, true_and]

variable {K : Keys P} {S : Sources P Unit}

theorem raw_step (pick : RawPick P m q h X) (e : P.SK ↪ Bits n)
    (B : Player P n m)
    (v : Two.Consistent S K) (ok : RawMatch R F K pick) :
    rate R F hh (plain e) fill k (fun _ ↦ B) pad S j.val b -
      rate R F hh (plain e) fill k (fun _ ↦ B) pad S (j.val+1) b =
    (rawCells F pick hh e fill k B pad j b).prob (Plain.supply S n m q h) 0 -
      (rawCells F pick hh e fill k B pad j b).prob (Plain.supply S n m q h) h := by
  let _ : Countable (Plain.Trial P n m q h) := rawCount
  let _ : MeasurableSingletonClass (Plain.Trial P n m q h) := rawMeas
  have eq (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      (rawCells F pick hh e fill k B pad j b).prob (Plain.supply S n m q h) c =
      (Plain.reserve S n m q h).real (kept R F hh (plain e) fill k (fun _ ↦ B) pad j s b) := by
    exact evaluate R F hh (plain e) fill k (fun _ ↦ B) pad j b s S _ (rawPick pick j)
      (fun i ↦ refreshRaw (scene (F i).mask K j) j) _
      (fun i ↦ refreshRaw_preserving S j (scene_preserving (F i).mask S v n h j))
      (fun i active w ↦ ok i j active (Plain.strip w))
      (fun w ↦ raw_run F pick hh e fill k B pad j b K w s c range now)
  rw [discount, eq j.val 0 (by omega) (by simp), eq (j.val+1) h (by omega) (by simp)]

theorem flex_step (pick : FlexPick P m q h X) (enc : P.DK → Bits n)
    (B : Derived.Tagged P n m q)
    (v : Two.Consistent S K)
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) (ok : FlexMatch R F K pick) :
    rate R F hh (derived enc) fill k B pad S j.val b -
      rate R F hh (derived enc) fill k B pad S (j.val+1) b =
    (flexCells F pick hh enc fill k B pad j b).prob (Plain.supply S n m q h) 0 -
      (flexCells F pick hh enc fill k B pad j b).prob (Plain.supply S n m q h) h := by
  let _ : Countable (FlexTrial P n m q h) := flexCount
  let _ : MeasurableSingletonClass (FlexTrial P n m q h) := flexMeas
  have eq (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      (flexCells F pick hh enc fill k B pad j b).prob (Plain.supply S n m q h) c =
      (Plain.reserve S n m q h).real (kept R F hh (derived enc) fill k B pad j s b) := by
    exact evaluate R F hh (derived enc) fill k B pad j b s S _ (flexPick pick j)
      (fun i ↦ refreshFlex enc (scene (F i).mask K j) j) _
      (fun i ↦ refreshFlex_preserving S j uniformKey (scene_preserving (F i).mask S v n h j))
      (fun i active w ↦ ok i j active (stripFlex w))
      (fun w ↦ flex_run F pick hh enc fill k B pad j b K w s c range now)
  rw [discount, eq j.val 0 (by omega) (by simp), eq (j.val+1) h (by omega) (by simp)]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
