module

public import Proofs.BeeKEM.Security.CommonCostRouteDispatch
public import Proofs.BeeKEM.Security.CommonPackCostKeyed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Route.Meter (Dispatch)

inductive Action where
  | set (b : Bool)
  | consult

namespace Action

def value (a : Bool) : Action → Bool
  | .set b => b
  | .consult => a

def execute (f : Unit → Tick Bool) : Action → Tick Bool
  | .set b => ⟨b,1⟩
  | .consult =>
    let y := f ()
    ⟨y.value,y.steps+2⟩

theorem execute_value (f : Unit → Tick Bool) (a : Action) :
    (execute f a).value = value (f ()).value a := by cases a <;> rfl

theorem execute_steps {p : Nat} (f : Unit → Tick Bool) (a : Action)
    (fee : a = .consult → (f ()).steps ≤ p) : (execute f a).steps ≤ p+2 := by
  cases a with
  | set => exact Nat.succ_le_succ (Nat.zero_le _)
  | consult => exact Nat.add_le_add_right (fee rfl) 2

end Action

abbrev Panel {n : Nat} (I : Fin n → Type) (B s : Nat) :=
  Vector (Vector ((i : Fin n) × {e : Dispatch (I i) Action // e.nodes ≤ s}) n) B

namespace Panel

variable {n : Nat} {I : Fin n → Type} {K : Type} {B s p : Nat}

def make (f : Fin B → (i : Fin n) → Dispatch (I i) Action)
    (budget : ∀ b i, (f b i).nodes ≤ s) : Panel I B s :=
  Vector.ofFn fun b ↦ Vector.ofFn fun i ↦ ⟨i,f b i,budget b i⟩

variable (T : Panel I B s) (b : Fin B) (u : Fin n)

def fetch : Dispatch (I u) Action :=
  let z := (T.get b).get u
  if h : z.1 = u then h ▸ z.2.val else .emit (.set false)

theorem fetch_make (f : Fin B → (i : Fin n) → Dispatch (I i) Action)
    (budget : ∀ a i, (f a i).nodes ≤ s) :
    fetch (make f budget) b u = f b u := by
  have pick {α : Type} {r : Nat} (a : Fin r → α) (i : Fin r) :
      (Vector.ofFn a).get i = a i := Vector.getElem_ofFn i.isLt
  unfold fetch make
  rw [pick,pick]
  simp

theorem fetch_bound : (fetch T b u).nodes ≤ s+1 := by
  let z := (T.get b).get u
  have ok : ∀ i j : Fin n, ∀ h : i = j, ∀ e : Dispatch (I i) Action,
      (h ▸ e : Dispatch (I j) Action).nodes = e.nodes := by
    intro i j h e
    subst j
    rfl
  simp only [fetch]
  split
  · rw [ok]
    exact z.2.property.trans (Nat.le_succ _)
  · exact Nat.succ_le_succ (Nat.zero_le _)

theorem size :
    (∑ a : Fin B, ∑ i : Fin n, ((T.get a).get i).2.val.nodes) ≤ B * (n * s) := by
  have per : ∀ a : Fin B, (∑ i : Fin n, ((T.get a).get i).2.val.nodes) ≤ n*s :=
    fun a ↦ by
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin n ↦ s)
        (fun i _ ↦ ((T.get a).get i).2.property)
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin B ↦ n*s) (fun a _ ↦ per a)

variable [DecidableEq K] (x : I u → K)

def decide : Action := Dispatch.value x (fetch T b u)

def run (f : Unit → Tick Bool) : Tick Bool :=
  let test := Dispatch.step x (fetch T b u)
  let y := Action.execute f test.value
  ⟨y.value,test.steps+y.steps+9⟩

theorem run_value (f : Unit → Tick Bool) :
    (run T b u x f).value = Action.value (f ()).value (decide T b u x) := by
  simp only [run,Dispatch.step_value,Action.execute_value,decide]

def price (s p : Nat) := 6*(s+1)+(p+2)+9

theorem run_steps (f : Unit → Tick Bool)
    (fee : decide T b u x = .consult → (f ()).steps ≤ p) :
    (run T b u x f).steps ≤ price s p := by
  simp only [run,Dispatch.step_value]
  exact Nat.add_le_add_right (Nat.add_le_add (Dispatch.within x (fetch_bound T b u))
    (Action.execute_steps f _ fee)) 9

theorem price_poly {s p : Nat → Nat} (ps : PolyBound s) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (s z) (p z)) :=
  (((PolyBound.const 6).mul (ps.add (PolyBound.const 1))).add
    (pp.add (PolyBound.const 2))).add (PolyBound.const 9)

end Panel

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
