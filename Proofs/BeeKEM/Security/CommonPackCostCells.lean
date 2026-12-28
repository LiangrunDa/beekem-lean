module

public import Proofs.BeeKEM.Security.CommonPackCostProgram
public import Proofs.BeeKEM.Security.CommonCostMix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly)
open AllowedTargets (combine)
open Compile.Selected (mergeRaw mergeRaw_steps mergeFlex mergeFlex_steps)

variable {P : Suite} {σ : Type} {n m q h k L M B p u r : Nat}
    {R : Decoder P n m q h L B} {J : Design m q k L M}
    (C : Locator R) (V : Program J) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (pad : Bits n) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (A : Code P m n σ) (T : Tagged P m n q σ) (i : Fin B)
    (j : Slot q) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P) (d : Fin h → Bits n)

def load : Tick (Input P n m q h) :=
  let tags := Derived.Meter.register j w.1.1.1 aux
  let out := Cost.Path.table fun l ↦ ⟨d l,4⟩
  ⟨⟨pool,w,tags.value,vs,out.value⟩,tags.steps+out.steps+6⟩

theorem load_value :
    (load j pool w aux vs d).value =
      ⟨pool,w,Function.update (Derived.tags w.1.1.1) j aux,vs,d⟩ := by
  simp only [load,Derived.Meter.register_value,table_value]

def inputCost (q h : Nat) := (q+1)*6+2 + fillBound h 4 + 6

theorem load_steps : (load j pool w aux vs d).steps ≤ inputCost q h := by
  simp only [load,inputCost]
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add (Derived.Meter.register_steps j w.1.1.1 aux)
  apply table_steps
  exact fun _ ↦ le_rfl

def inspect : Tick Bool :=
  let x := load j pool w aux vs d
  let y := evaluate C V hh g fill pad T j b i x.value
  ⟨y.value,x.steps+y.steps+3⟩

theorem inspect_value :
    (inspect C V hh g fill pad T i j b pool w aux vs d).value =
      Pack.run R (active J hh g fill (Actor.select T) pad) j b i
        ⟨pool,w,Function.update (Derived.tags w.1.1.1) j aux,vs,d⟩ := by
  simp only [inspect,evaluate_value,load_value]

def cellCost (q h N p r u : Nat) := inputCost q h + work q h N p r u + 3

theorem inspect_steps (cheap : C.Within r) (limit : V.Within p) (acting : Actor.Fits T u) :
    (inspect C V hh g fill pad T i j b pool w aux vs d).steps ≤
      cellCost q h (count m q h) p r u :=
  Nat.add_le_add_right (Nat.add_le_add (load_steps j pool w aux vs d)
    (evaluate_steps C V hh g fill pad T j b i _ cheap limit acting)) 3

def plainCode : Raw.Machine.Code (original J R hh fill pad e (A.player (q+1)) i) :=
  fun j b ↦ {
    run := fun pool w vs d ↦ inspect C V hh (plain e) fill pad (fixed q A) i j b pool w
      (Derived.tags w.1.1.1 j) vs d
    correct := by
      intro pool w vs d
      rw [inspect_value,Function.update_eq_self]
      rfl }

def flexCode : Flex.Machine.Code (exported J R hh fill pad enc (Actor.select T) i) :=
  fun j b ↦ {
    run := fun pool w aux vs d ↦ inspect C V hh (derived enc) fill pad T i j b pool w aux vs
      (enc ∘ d)
    correct := fun pool w aux vs d ↦ inspect_value C V hh (derived enc) fill pad T i
      j b pool w aux vs (enc ∘ d) }

theorem plain_limited (cheap : C.Within r) (limit : V.Within p) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (plainCode C V hh fill pad e A i) (cellCost q h (count m q h) p r u) :=
  fun j b pool w vs d ↦ inspect_steps C V hh (plain e) fill pad (fixed q A) i j b pool w
    (Derived.tags w.1.1.1 j) vs d cheap limit (fixed_fits acting)

theorem flex_limited (cheap : C.Within r) (limit : V.Within p) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flexCode C V hh fill pad enc T i) (cellCost q h (count m q h) p r u) :=
  fun j b pool w aux vs d ↦ inspect_steps C V hh (derived enc) fill pad T i j b pool w aux vs
    (enc ∘ d) cheap limit acting

def rawBatch : Raw.Machine.Code (combine (original J R hh fill pad e (A.player (q+1)))) :=
  mergeRaw (plainCode C V hh fill pad e A) 0

def flexBatch : Flex.Machine.Code (combine (exported J R hh fill pad enc (Actor.select T))) :=
  mergeFlex (flexCode C V hh fill pad enc T) 0

def total (q h N p r u : Nat) := cellCost q h N p r u + 8

theorem rawBatch_limited (cheap : C.Within r) (limit : V.Within p) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (rawBatch C V hh fill pad e A) (total q h (count m q h) p r u) :=
  mergeRaw_steps (V := plainCode C V hh fill pad e A)
    (fun i ↦ plain_limited C V hh fill pad e A i cheap limit acting) 0

theorem flexBatch_limited (cheap : C.Within r) (limit : V.Within p) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flexBatch C V hh fill pad enc T) (total q h (count m q h) p r u) :=
  mergeFlex_steps (V := flexCode C V hh fill pad enc T)
    (fun i ↦ flex_limited C V hh fill pad enc T i cheap limit acting) 0

theorem total_poly {q h N p r u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (fun z ↦ total (q z) (h z) (N z) (p z) (r z) (u z)) :=
  let labels := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let inputs := (labels.add (fill_poly ph (PolyBound.const 4))).add (PolyBound.const 6)
  ((inputs.add (work_poly pq ph pn pp pr pu)).add (PolyBound.const 3)).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
