module

public import Proofs.BeeKEM.Security.CommonCostAdaptivePast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Past

open Cost (Tick)
open Select.Meter.Log (fillBound fill_poly)

variable {P : Suite} {m q h : Nat}

def initial (w : Inputs P m q h) (a : User m) : Route.Initial P m :=
  fun u ↦ @ite P.PK (u = a) inferInstance (w (.localKey a)).1 (w (.registered u))

theorem initial_tape (x : Draw P m q h) (a : User m) :
    initial (Adaptive.tape x) a = Route.registry x := by
  funext u
  rw [initial]
  by_cases eq : u = a <;> simp only [eq,↓reduceIte]
  · subst u
    rfl
  · rfl

theorem initial_agree {w y : Inputs P m q h} (a : User m) {M : Mask m q}
    (same : Agree M w y) (localOnly : M.initial a = false)
    (publicElse : ∀ u, u ≠ a → M.initial u = true) :
    initial w a = initial y a := by
  funext u
  rw [initial,initial]
  by_cases eq : u = a <;> simp only [eq,↓reduceIte]
  · exact congrArg (fun t : Batch.Pair P ↦ t.1)
      (same (.localKey a) (by simp only [Field.allowed,localOnly,Bool.not_false]))
  · exact same (.registered u) (publicElse u eq)

variable {w : Inputs P m q h} (R : Reader w) (a : User m)

def oneKey (u : User m) : Tick P.PK :=
  if u = a then
    let pair := R.get (.localKey a)
    ⟨pair.value.1,pair.steps+4⟩
  else
    let key := R.get (.registered u)
    ⟨key.value,key.steps+3⟩

def registry : Tick (Route.Initial P m) := Cost.Path.table (oneKey R a)

theorem oneKey_value (u : User m) : (oneKey R a u).value = initial w a u := by
  rw [oneKey, initial]
  by_cases eq : u = a <;> simp only [eq,↓reduceIte]
  · exact congrArg (fun t : Batch.Pair P ↦ t.1) (R.correct (.localKey a))
  · exact R.correct (.registered u)

theorem registry_value : (registry R a).value = initial w a := by
  rw [registry, Cost.Path.table_value]
  exact funext (oneKey_value R a)

def registryCost (m h : Nat) := fillBound (m+1) (readCost h + 4)

theorem registry_steps (cheap : R.Within) :
    (registry R a).steps ≤ registryCost m h := by
  apply Cost.Path.table_steps
  intro u
  rw [oneKey]
  split
  · exact Nat.add_le_add_right (cheap _) 4
  · exact Nat.add_le_add (cheap _) (by decide : 3 ≤ 4)

theorem registry_poly {m h : Nat → Nat} (pm : PolyBound m) (ph : PolyBound h) :
    PolyBound (fun z ↦ registryCost (m z) (h z)) :=
  fill_poly (pm.add (PolyBound.const 1)) ((read_poly ph).add (PolyBound.const 4))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Past
