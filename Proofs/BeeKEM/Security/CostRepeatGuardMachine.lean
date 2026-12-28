module

public import Proofs.BeeKEM.Security.CostRepeatGuardMix
public import Proofs.BeeKEM.Security.CostRepeatPatch
public import Proofs.BeeKEM.Security.GuardMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

structure Cache (P : Suite) (q : Nat) where
  read : Bool → Repeated.Entry q → P.PK
  selected : Patch P

variable {P : Suite} {q : Nat} {i : Slot q} (u : Bool) (r : Earlier i)
    (side : Draw P q) (vs : Fin 2 → Version P)

def cache : Tick (Cache P q) :=
  let b := Pool.lookup r.val (vs 0).boxes
  let recipient := (b.value.map Prod.fst).getD (vs 0).focus
  let read := fun (a : Bool) (j : Repeated.Entry q) ↦
    if a = u ∧ j = i.succ then (vs 0).focus
    else if a = !u ∧ j = early i r then recipient else key side a j
  let one := {vs 0 with boxes := b.value.toList}
  ⟨⟨read, (vs 0).focus, [vs 1, one]⟩, b.steps + 12⟩

theorem cache_read :
    (cache u r side vs).value.read = Repeated.Guard.read u r side vs := by
  simp only [cache, Pool.lookup_value]
  rfl

theorem cache_selected :
    (cache u r side vs).value.selected = Repeated.Guard.packetAt r vs := by
  simp only [cache, Pool.lookup_value, Repeated.Guard.packetAt, Batch.Pool.one]

theorem cache_steps : (cache u r side vs).steps ≤ 2 * (q+1) + 12 :=
  Nat.add_le_add_right ((Pool.lookup_steps _ _).trans
    (Nat.mul_le_mul_left 2 (r.isLt.trans_le i.isLt))) 12

namespace Cache

variable (c : Cache P q)

def patch (u : Bool) (i : Slot q) (side : Draw P q) (a : Bool) (j : Slot q) (pk : P.PK) :
    Tick (Patch P) :=
  if a = u ∧ j = i then ⟨c.selected, 5⟩
  else
    let pool := prefixOf (P := P) (c.read (!a)) j
    let hit := locateKey pool pk
    ⟨sendOther side u i a j pk (c.read a j.succ) hit.value, hit.steps + 45⟩

theorem patch_value (a : Bool) (j : Slot q) (pk : P.PK) :
    ((cache u r side vs).value.patch u i side a j pk).value =
      Repeated.Guard.simulate side u r vs a j pk := by
  simp only [patch, cache_read, cache_selected, Repeated.Guard.simulate]
  split
  · rfl
  · exact sendOther_value _ _ _ _ _ _ _ _

theorem patch_steps (a : Bool) (j : Slot q) (pk : P.PK) :
    (c.patch u i side a j pk).steps ≤ 7 * (q+1) + 50 := by
  rw [patch]
  split
  · exact (show 5 ≤ _ from by omega)
  · exact (Nat.add_le_add_right (locateKey_steps _ _) 45).trans (by
      have := j.isLt
      omega)

def approve (u : Bool) (r : Earlier i) (p : Public.Root Bool P) : Tick Bool :=
  if p.author = u then
    match p.tree.key (!u) with
    | none => ⟨false, 5⟩
    | some pk =>
      let ps := prefixOf (P := P) (c.read (!u)) i
      let hit := locateKey ps pk
      ⟨decide (hit.value = some r), hit.steps + 8⟩
  else ⟨false, 2⟩

theorem approve_value (p : Public.Root Bool P) :
    ((cache u r side vs).value.approve u r p).value = Repeated.Guard.pick u r side vs p := by
  by_cases eq : p.author = u
  · simp only [approve, eq, ↓reduceIte, Repeated.Guard.pick, decide_true, Bool.true_and,
      cache_read]
    cases p.tree.key (!u) with
    | none => rfl
    | some pk =>
      simp only [locateKey_value]
      split <;> simp
  · simp [approve, Repeated.Guard.pick, eq]

theorem approve_steps (p : Public.Root Bool P) :
    (c.approve u r p).steps ≤ 7 * (q+1) + 13 := by
  rw [approve]
  split
  · split
    · exact (show 5 ≤ _ from by omega)
    · exact (Nat.add_le_add_right (locateKey_steps _ _) 8).trans (by
        have := i.isLt
        omega)
  · exact (show 2 ≤ _ from by omega)

def inputs (u : Bool) (i : Slot q) (side : Draw P q) : Public.Inputs Bool P where
  initial a := c.read a 0
  patch a j t := (c.patch u i side a (slot q j) ((t.key (!a)).getD c.selected.personal)).value
  compromise a ps := (release side a ps).value

theorem inputs_eq :
    (cache u r side vs).value.inputs u i side = Repeated.Guard.machine u r side vs := by
  unfold inputs Repeated.Guard.machine
  congr 1
  · rw [cache_read]
  · funext a j t
    rw [patch_value, cache_selected]
    rfl
  · funext a ps
    exact release_value side a ps

end Cache

def give (side : Draw P q) (a : Bool) (pk : P.PK) : Tick Bool :=
  let hit := locateKey (key side a) pk
  ⟨hit.value.isSome, hit.steps + 2⟩

theorem give_value (a : Bool) (pk : P.PK) :
    (give side a pk).value = Repeated.Guard.give side a pk := by
  simp only [give, locateKey_value, Repeated.Guard.give]
  split <;> rename_i h <;> simp only [h, decide_true, decide_false, Option.isSome_some,
    Option.isSome_none]

theorem give_steps (a : Bool) (pk : P.PK) :
    (give side a pk).steps ≤ 7 * (q+2) + 7 :=
  (Nat.add_le_add_right (locateKey_steps (key side a) pk) 2).trans (by omega)

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
