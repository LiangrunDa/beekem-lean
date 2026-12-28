module

public import Proofs.BeeKEM.Security.CommonVisiblePrograms

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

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

variable {K : Keys P} {S : Sources P Unit}

theorem raw_step (pick : Original P m q h X) (e : P.SK ↪ Bits n)
    (B : Player P n m)
    (v : Two.Consistent S K) (ok : RawReady R F K pick) :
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

theorem flex_step (pick : Tagged P m q h X) (enc : P.DK → Bits n)
    (B : Derived.Tagged P n m q)
    (v : Two.Consistent S K)
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) (ok : FlexReady R F K pick) :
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

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
