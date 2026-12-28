module

public import Proofs.BeeKEM.Security.CommonFinite
public import Proofs.BeeKEM.Security.SelectCostActorEngine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open Cost (Tick ViewBound)
open IdealSecret
open Wide.Meter (Cache)
open Select.Meter (input walk_log walk_steps walk_value turnBound step_poly)
open Meter.Actor (Code surcharge surcharge_poly)

variable {P : Suite} {σ : Type} {m q n h u p : Nat}

structure Checker (test : Transcript (User m) → Bool) where
  run : Transcript (User m) → Tick Bool
  correct : ∀ t, (run t).value = test t

namespace Checker

variable {test : Transcript (User m) → Bool} (d : Checker test)

def Within (q p : Nat) := ∀ t, t.log.length ≤ q+1 → ViewBound t.log (q+1) → (d.run t).steps ≤ p

variable (M : Mask m q) (fill : P.SK) (bk : Book P) (C : Cache P m q h) (hh : 0 < h)
    (k j : Nat) (t : Nat → Bits n) (value : Public.Root (User m) P → Bits n)
    (A : Code P m n σ)

def play : Tick Bool :=
  let hello := A.boot (.inl (.ready (input M fill bk C hh).initial))
  let run := A.guarded M fill bk C hh k j t value (q+1) hello.value (none, ∅)
  let last := d.run run.value
  ⟨last.value, hello.steps + run.steps + last.steps + 5⟩

theorem play_value :
    (d.play M fill bk C hh k j t value A).value =
      test ((((input M fill bk C hh).tree (monitor M C.book bk (A.player (q+1))) k).fill value).eval
        (ReadTree.cut j t)) := by
  have eq := walk_value M fill bk C hh k j t value (none, ∅)
    (A.player (q+1) (.inl (.ready (input M fill bk C hh).initial))) 0 id
  simp only [play, correct, Meter.Actor.guarded_value]
  exact congrArg test eq

def bound (q h N p u : Nat) := (q+1) * turnBound q h N + 3 + surcharge q u + p + 5

theorem play_steps (cap : bk.length ≤ count m q h) (limit : d.Within q p)
    (price : A.Within (q+1) u) :
    (d.play M fill bk C hh k j t value A).steps ≤ bound q h (count m q h) p u := by
  let hello := Sum.inl (α := Reply (User m) P) (β := Option (Bits n))
    (.ready (input M fill bk C hh).initial)
  have start := price.boot hello
  have paid := A.guarded_steps M fill bk C hh k j t value price (q+1) 0 _
    (none, ∅) (.start hello) (Nat.zero_add _).le
  have query := A.compile_within (q+1) (A.boot hello).value
  have steps := walk_steps M fill bk C hh k j t value cap (none, ∅) query (Nat.zero_add _).le
  have log := walk_log M fill bk C hh k j t value (none, ∅) query (Nat.zero_add _).le
  have last := limit _ log.1 log.2
  dsimp only [hello] at start paid steps last
  simp only [play, Meter.Actor.guarded_value, bound, surcharge]
  omega

theorem bound_poly {q h N p u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z) (p z) (u z)) :=
  let each := (step_poly pq ph pn).add (PolyBound.const 26)
  let loop := ((pq.add (PolyBound.const 1)).mul each).add (PolyBound.const 3)
  ((loop.add (surcharge_poly pq pu)).add pp).add (PolyBound.const 5)

end Checker

open Meter.Actor (Tagged select)
open Select.Meter (publicInputs load load_value load_steps loadBound load_poly
  grids grids_value grids_steps gridBound grid_poly independent_grid
  prepare prepare_book prepare_value prepare_steps prepareBound prepare_poly
  fromSide fromSide_book fromSide_value fromSide_steps)

variable (F : Component m q) (d : Checker F.test)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat) (A : Tagged P m n q σ)
    (pad : Bits n) (j : Slot q) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (a : Fin h → Bits n)

def drive (ids : Tick (Slot q → P.PK)) (bits : Tick (Plain.Grid n q h)) (c : Tick (Cache P m q h)) :
    Tick Bool :=
  let keys := load F.mask w.1.1.1
  let player := A ids.value
  let z := d.play F.mask fill keys.value c.value hh k (cut q b) (Position.extend w.1.1.2 pad)
    (Plain.read hh pad bits.value) player.value
  ⟨z.value, keys.steps + ids.steps + bits.steps + c.steps + player.steps + z.steps + 12⟩

theorem drive_value (ids : Tick (Slot q → P.PK)) (bits : Tick (Plain.Grid n q h))
    (c : Tick (Cache P m q h)) :
    (drive F d hh fill k A pad b w ids bits c).value =
      execute F hh fill k pad c.value.book (book F.mask w.1.1.1)
        (publicInputs F.mask hh c.value) (select A ids.value) bits.value w.1.1.2 b := by
  simp only [drive, load_value, Checker.play_value]
  rfl

def driveBound (q h N p u : Nat) :=
  loadBound N + ((q+1)*6+2) + gridBound q h + prepareBound q h N +
    u + Checker.bound q h N p u + 12

theorem drive_steps (limit : d.Within q p) (price : Meter.Actor.Fits A u)
    {ids : Tick (Slot q → P.PK)} {bits : Tick (Plain.Grid n q h)} {c : Tick (Cache P m q h)}
    (idBound : ids.steps ≤ (q+1)*6+2) (grid : bits.steps ≤ gridBound q h)
    (cache : c.steps ≤ prepareBound q h (count m q h)) :
    (drive F d hh fill k A pad b w ids bits c).steps ≤ driveBound q h (count m q h) p u := by
  have cap : (load F.mask w.1.1.1).value.length ≤ count m q h := by
    rw [load_value]
    exact book_length _ _
  apply Nat.add_le_add_right _ 12
  apply Nat.add_le_add _ (d.play_steps _ fill _ _ hh k _ _ _ _ cap limit (price ids.value).2)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (load_steps F.mask w.1.1.1) idBound) grid) cache)
    (price ids.value).1

def perform : Tick Bool :=
  let x := w.1.1.1
  let run := if F.mask.row j then
      drive F d hh fill k A pad b w (Derived.Meter.register j x aux)
        (grids g F.mask j x w.2 a) (prepare F.mask fill j pool x vs)
    else
      drive F d hh fill k A pad b w (Derived.Meter.register j x (Derived.tags x j))
        (grids g F.mask j x w.2 (raw g x j)) (fromSide F.mask fill x j.val)
  ⟨run.value, run.steps + 6⟩

theorem perform_value :
    (perform F d hh g fill k A pad j b pool w aux vs a).value =
      if F.mask.row j then observe F hh g fill k pad j b pool w
        (select A (Function.update (Derived.tags w.1.1.1) j aux)) vs a
      else full F hh g fill k (select A) pad j.val b w := by
  simp only [perform]
  split
  · rw [drive_value, prepare_book, prepare_value, Derived.Meter.register_value, grids_value]
    rfl
  · rw [drive_value, fromSide_book, fromSide_value, Derived.Meter.register_value,
      Function.update_eq_self, independent_grid]
    rfl

def bound (q h N p u : Nat) := driveBound q h N p u + 6

theorem perform_steps (limit : d.Within q p) (price : Meter.Actor.Fits A u) :
    (perform F d hh g fill k A pad j b pool w aux vs a).steps ≤
      bound q h (count m q h) p u := by
  simp only [perform]
  apply Nat.add_le_add_right _ 6
  split
  · exact drive_steps F d hh fill k A pad b w limit price (Derived.Meter.register_steps _ _ _)
      (grids_steps g _ j _ w.2 a) (prepare_steps _ fill j pool _ vs)
  · exact drive_steps F d hh fill k A pad b w limit price (Derived.Meter.register_steps _ _ _)
      (grids_steps g _ j _ w.2 _) (fromSide_steps _ fill _ _)

theorem bound_poly {q h N p u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ bound (q z) (h z) (N z) (p z) (u z)) :=
  let ids := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let run := (((((load_poly pn).add ids).add (grid_poly pq ph)).add
    (prepare_poly pq ph pn)).add pu).add (Checker.bound_poly pq ph pn pp pu)
  (run.add (PolyBound.const 12)).add (PolyBound.const 6)

variable (e : P.SK ↪ Bits n) (enc : P.DK → Bits n) (B : Code P m n σ)

def rawCode : Raw.Machine.Code (rawCells F hh e fill k (B.player (q+1)) pad) :=
  fun i bit ↦ {
    run := fun ps side versions out ↦ perform F d hh (plain e) fill k (Meter.Actor.fixed q B)
      pad i bit ps side (Derived.tags side.1.1.1 i) versions out
    correct := fun ps side versions out ↦ perform_value F d hh (plain e) fill k
      (Meter.Actor.fixed q B) pad i bit ps side _ versions out }

def flexCode : Flex.Machine.Code (flexCells F hh enc fill k (select A) pad) :=
  fun i bit ↦ {
    run := fun ps side tag versions out ↦ perform F d hh (derived enc) fill k A pad
      i bit ps side tag versions (enc ∘ out)
    correct := fun ps side tag versions out ↦ perform_value F d hh (derived enc) fill k
      A pad i bit ps side tag versions (enc ∘ out) }

theorem rawLimited (limit : d.Within q p) (price : B.Within (q+1) u) :
    Raw.Machine.Limited (rawCode F d hh fill k pad e B) (bound q h (count m q h) p u) :=
  fun i bit ps side versions out ↦ perform_steps F d hh (plain e) fill k
    (Meter.Actor.fixed q B) pad i bit ps side _ versions out limit (Meter.Actor.fixed_fits price)

theorem flexLimited (limit : d.Within q p) (price : Meter.Actor.Fits A u) :
    Flex.Machine.Limited (flexCode F d hh fill k A pad enc) (bound q h (count m q h) p u) :=
  fun i bit ps side tag versions out ↦ perform_steps F d hh (derived enc) fill k
    A pad i bit ps side tag versions (enc ∘ out) limit price

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
