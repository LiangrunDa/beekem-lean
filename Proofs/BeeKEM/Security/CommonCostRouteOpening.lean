module

public import Proofs.BeeKEM.Security.CommonCostRouteMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Opening

open Cost (Tick)
open Cost.Path (table_value table_steps)

variable {P : Suite} {X : Type} {m q h b n r : Nat}

structure Ports (m q b : Nat) where
  user : Fin b → User m
  pool : Slot q → Fin b → Bool

variable (c : Ports m q b) (F : X → Component m q)

def Consistent : Prop :=
  ∀ i j, (F i).mask.row j = true → ∀ a, (F i).mask.initial (c.user a) = c.pool j a

def keys (x : Draw P m q h) (a : Fin b) : P.PK := table x (init (c.user a))

def fetch (j : Slot q) (ps : Index m q h → P.PK) (x : Draw P m q h) : Tick (Fin b → P.PK) :=
  Cost.Path.table fun a ↦
    ⟨if c.pool j a then ps (code m q h (init (c.user a))) else keys c x a,10⟩

theorem fetch_steps (j : Slot q) (ps : Index m q h → P.PK) (x : Draw P m q h) :
    (fetch c j ps x).steps ≤ b*13+2 := table_steps (p := 10) fun _ ↦ le_rfl

theorem fetch_eq (K : Keys P) (j : Slot q) (w : Wide.Sample P n m q h)
    (M : Mask m q) (ok : ∀ a, M.initial (c.user a) = c.pool j a) :
    (fetch c j w.2 w.1.1.2.1.1).value = keys c (world M K j w) := by
  simp only [fetch,table_value,keys]
  funext a
  cases sel : c.pool j a with
  | true =>
    exact (name_old M K j w (a := init (c.user a)) trivial ((ok a).trans sel)).symm
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,keys,table,world,refresh]
    rw [assign_keep M j _ (a := init (c.user a)) ((ok a).trans sel)]

def original (f : (Fin b → P.PK) → X) : Branch P m q h X :=
  fun x ↦ f (keys c x)

def derived (g : (Fin b → P.PK) → (Slot q → P.PK) → X) : Branch P m q h X :=
  fun x ↦ g (keys c x) (Derived.tags x)

def choose (f : (Fin b → P.PK) → X) : RawPick P m q h X :=
  fun j ps x ↦ f (fetch c j ps x).value

def chooseTag (g : (Fin b → P.PK) → (Slot q → P.PK) → X) : FlexPick P m q h X :=
  fun j ps x y ↦ g (fetch c j ps x).value (Function.update (Derived.tags x) j y)

theorem stable_raw (f : (Fin b → P.PK) → X) : Stable (h := h) (original c f) F :=
  fun _ _ ↦ Iff.rfl

theorem stable_flex (g : (Fin b → P.PK) → (Slot q → P.PK) → X) :
    Stable (h := h) (derived c g) F := fun _ _ ↦ Iff.rfl

theorem match_raw (K : Keys P) (f : (Fin b → P.PK) → X) (ok : Consistent c F) :
    RawMatch (h := h) (original c f) F K (choose c f) := by
  intro i j active n w
  rw [choose,original,fetch_eq c K j w _ (ok i j active)]

theorem match_flex (K : Keys P) (g : (Fin b → P.PK) → (Slot q → P.PK) → X)
    (ok : Consistent c F) :
    FlexMatch (h := h) (derived c g) F K (chooseTag c g) := by
  intro i j active n w
  rw [chooseTag,derived,fetch_eq c K j w _ (ok i j active),tags_eq (F i).mask K j w]

section Raw

variable {f : (Fin b → P.PK) → X} (run : (Fin b → P.PK) → Tick X)
    (eq : ∀ x, (run x).value = f x)

def codeRaw : Picker (ignoreTag (h := h) (choose c f)) :=
  rawPicker (fun j ps x ↦
    let k := fetch c j ps x
    let out := run k.value
    ⟨out.value,k.steps+out.steps+3⟩) (fun _ _ _ ↦ eq _)

theorem codeRaw_within (bound : ∀ x, (run x).steps ≤ r) :
    (codeRaw (h := h) c run eq).Within (b*13+2+r+3) :=
  fun j ps x _ ↦ Nat.add_le_add_right (Nat.add_le_add (fetch_steps c j ps x) (bound _)) 3

end Raw

section Tagged

variable {g : (Fin b → P.PK) → (Slot q → P.PK) → X}
    (run : (Fin b → P.PK) → (Slot q → P.PK) → Tick X)
    (eq : ∀ x y, (run x y).value = g x y)

def codeFlex : Picker (h := h) (chooseTag c g) where
  run j ps x y :=
    let k := fetch c j ps x
    let tags := Derived.Meter.register j x y
    let out := run k.value tags.value
    ⟨out.value,k.steps+tags.steps+out.steps+4⟩
  correct j ps x y := by simp only [eq, Derived.Meter.register_value, chooseTag]

theorem codeFlex_within (bound : ∀ x y, (run x y).steps ≤ r) :
    (codeFlex (h := h) c run eq).Within (b*13+2+((q+1)*6+2)+r+4) :=
  fun j ps x y ↦ Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (fetch_steps c j ps x) (Derived.Meter.register_steps j x y)) (bound _ _)) 4

end Tagged

theorem raw_poly {b r : Nat → Nat} (pb : PolyBound b) (pr : PolyBound r) :
    PolyBound (fun z ↦ b z*13+2+r z+3) :=
  (((pb.mul (PolyBound.const 13)).add (PolyBound.const 2)).add pr).add (PolyBound.const 3)

theorem flex_poly {b r q : Nat → Nat} (pb : PolyBound b) (pq : PolyBound q) (pr : PolyBound r) :
    PolyBound (fun z ↦ b z*13+2+((q z+1)*6+2)+r z+4) :=
  let head := (pb.mul (PolyBound.const 13)).add (PolyBound.const 2)
  let ids := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  ((head.add ids).add pr).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Opening
