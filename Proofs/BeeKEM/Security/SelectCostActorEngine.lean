module

public import Proofs.BeeKEM.Security.SelectCostActorGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open Cost (Tick)
open IdealSecret
open Wide.Meter (Cache)

abbrev Tagged (P : Suite) (m n q : Nat) (σ : Type) :=
  (Slot q → P.PK) → Tick (Code P m n σ)

variable {σ : Type} {P : Suite} {m n q h L p u : Nat}

def fixed (q : Nat) (A : Code P m n σ) : Tagged P m n q σ := fun _ ↦ ⟨A, 0⟩

def select (A : Tagged P m n q σ) : Derived.Tagged P n m q :=
  fun ids ↦ (A ids).value.player (q+1)

def Fits (A : Tagged P m n q σ) (u : Nat) :=
  ∀ ids, (A ids).steps ≤ u ∧ (A ids).value.Within (q+1) u

theorem fixed_fits {A : Code P m n σ} (price : A.Within (q+1) u) : Fits (fixed q A) u :=
  fun _ ↦ ⟨Nat.zero_le _, price⟩

theorem select_queries (A : Tagged P m n q σ) (ids : Slot q → P.PK) :
    Game.QueryBound (select A ids) (q+1) :=
  (A ids).value.queryBound (q+1)

def extra (q u : Nat) := u + surcharge q u

theorem extra_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ extra (q z) (u z)) := pu.add (surcharge_poly pq pu)

variable (F : Plan m q L) (cls : Classifier F.part) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (k : Nat) (A : Tagged P m n q σ) (pad : Bits n)
    (i : Slot q) (r : Fin L) (j : Slot q) (b : Bool)
    (pool : Index m q h → P.PK) (w : Plain.Reserve P n m q h) (aux : P.PK)
    (vs : Fin h → Version P) (d : Fin h → Bits n)

section Drive

variable (ids : Tick (Slot q → P.PK)) (a : Tick (Plain.Grid n q h)) (c : Tick (Cache P m q h))

def begin : Tick Bool :=
  let M := F.mask i r
  let keys := load M w.1.1.1
  let selected := A ids.value
  let z := selected.value.guardPlay M fill keys.value c.value hh k (FlexEnd.At.cut i b)
    (Position.extend w.1.1.2 pad) (Plain.read hh pad a.value) cls i r
  ⟨z.value, keys.steps + ids.steps + a.steps + c.steps + selected.steps + z.steps + 12⟩

theorem begin_value : (begin F cls hh fill k A pad i r b w ids a c).value =
    (drive F cls hh fill k (select A) pad i r b w ids a c).value := by
  simp only [begin, guardPlay_value, drive, select]

theorem begin_steps (price : Fits A u) :
    (begin F cls hh fill k A pad i r b w ids a c).steps ≤
      (drive F cls hh fill k (select A) pad i r b w ids a c).steps + extra q u := by
  obtain ⟨start, active⟩ := price ids.value
  have pay := (A ids.value).value.guardPlay_steps (F.mask i r) fill (load (F.mask i r) w.1.1.1).value
    c.value hh k (FlexEnd.At.cut i b) (Position.extend w.1.1.2 pad) (Plain.read hh pad a.value)
    cls i r active
  simp only [begin, drive, select, extra]
  omega

end Drive

def perform : Tick Bool :=
  let x := w.1.1.1
  let M := F.mask i r
  let run := if M.row j then
      begin F cls hh fill k A pad i r b w (Derived.Meter.register j x aux)
        (grids g M j x w.2 d) (prepare M fill j pool x vs)
    else
      begin F cls hh fill k A pad i r b w (Derived.Meter.register j x (Derived.tags x j))
        (grids g M j x w.2 (raw g x j)) (fromSide M fill x j.val)
  ⟨run.value, run.steps + 6⟩

theorem perform_value :
    (perform F cls hh g fill k A pad i r j b pool w aux vs d).value =
      (Meter.perform F cls hh g fill k (select A) pad i r j b pool w aux vs d).value := by
  simp only [perform, Meter.perform]
  split <;> exact begin_value _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem perform_steps (price : Fits A u) (limit : cls.Within p) :
    (perform F cls hh g fill k A pad i r j b pool w aux vs d).steps ≤
      bound q h (count m q h) p + extra q u := by
  apply le_trans _ (Nat.add_le_add_right (Meter.perform_steps F cls hh g fill k (select A)
    pad i r j b pool w aux vs d limit (select_queries A)) (extra q u))
  simp only [perform, Meter.perform]
  split <;> rw [Nat.add_right_comm _ 6] <;>
    exact Nat.add_le_add_right (begin_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ price) 6

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
