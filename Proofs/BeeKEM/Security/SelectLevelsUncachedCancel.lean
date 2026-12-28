module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Batch.Path
open Groups (originalRate publicRate)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (fill : P.SK)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def mask (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)
    (r : Nat) : Derived.Tagged P n m q :=
  fun ids ↦ player fill (i.val+1) k r (A ids)

def active (b : Nat) (seed : Draw P m q h) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ Witness hh K fill k b i seed t

def quiet (b : Nat) (seed : Draw P m q h) (t : Transcript (User m)) :=
  Screen.Accept k i.val t ∧ ¬ Witness hh K fill k b i seed t

local notation "side" r => mask fill k A i r

theorem quiet_eq (b : Nat) (bit : Bool) :
    let D := generate m q h hh K e
    Endpoint.actual D f (fun x ↦ (side (b+1)) (Derived.tags x)) k (quiet hh K fill k i b) bit =
      Endpoint.actual D f (fun x ↦ (side b) (Derived.tags x)) k (quiet hh K fill k i b) bit := by
  intro D
  ext ω
  let run := fun r ↦ (D.derived f).game.run ((side r) (Derived.tags ω.1)) k (fun _ ↦ bit) ω
  change quiet hh K fill k i b ω.1 (Public.visible (run (b+1))) ↔
    quiet hh K fill k i b ω.1 (Public.visible (run b))
  by_cases eq : run (b+1) = run b
  · rw [eq]
  have both {r : Nat} := witness hh K e ω.1 f k (fun _ ↦ bit) ω.2 (A (Derived.tags ω.1)) i fill
    (b := b) (r := r) eq
  exact iff_of_false (fun h ↦ h.2 (both (Nat.le_succ b))) (fun h ↦ h.2 (both le_rfl))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def term (b r : Nat) :=
  originalRate hh K e f k (side r) S (active hh K fill k i b)

noncomputable def slope (b : Nat) :=
  diff (term hh K e fill f k A i S b (b+1)) - diff (term hh K e fill f k A i S b b)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem term_eq (b r : Nat) (bit : Bool) :
    term hh K e fill f k A i S b r bit =
      publicRate hh K e f k (side r) S (Screen.Accept k i.val) bit -
        originalRate hh K e f k (side r) S (quiet hh K fill k i b) bit := by
  let D := generate m q h hh K e
  let V := fun a ↦ Endpoint.actual D f (fun x ↦ (side r) (Derived.tags x)) k a bit
  let H := fun (_ : Draw P m q h) ↦ Screen.Accept (U := User m) k i.val
  have mono : V (quiet hh K fill k i b) ⊆ V H := fun _ hit ↦ hit.1
  have cut : V (active hh K fill k i b) = V H \ V (quiet hh K fill k i b) := by
    ext ω
    simp only [V,H,Endpoint.actual,Set.mem_ofPred_eq,Set.mem_sdiff,active,quiet]
    tauto
  change (law (draws S m q h) (uniform n)).real (V (active hh K fill k i b)) = _
  rw [cut,measureReal_sdiff mono (Endpoint.measurable _ _ _ _ _ _)]
  rfl

theorem cancel (b : Nat) (bit : Bool) :
    term hh K e fill f k A i S b (b+1) bit - term hh K e fill f k A i S b b bit =
      publicRate hh K e f k (side (b+1)) S (Screen.Accept k i.val) bit -
        publicRate hh K e f k (side b) S (Screen.Accept k i.val) bit := by
  rw [term_eq,term_eq]
  have eq : originalRate hh K e f k (side (b+1)) S (quiet hh K fill k i b) bit =
      originalRate hh K e f k (side b) S (quiet hh K fill k i b) bit :=
    congrArg (Measure.real _) (quiet_eq hh K e fill f k A i b bit)
  rw [eq,sub_sub_sub_cancel_right]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
