module

public import Proofs.BeeKEM.Security.CommonPackCostCells
public import Proofs.BeeKEM.Security.CommonCostRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Route.Meter (Parts)
open AllowedTargets (combine)
open Compile.Selected (mergeRaw mergeRaw_steps mergeFlex mergeFlex_steps)
open Select.Meter.Log (fillBound fill_poly)

namespace Observation

variable {P : Suite} {σ : Type} {n m q h L B p u r c : Nat}
    {R : Decoder P n m q h L B} {F : Fin L → Component m q}
    (C : Locator R) (V : Parts F) (k : Nat) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (pad : Bits n) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (A : Code P m n σ) (T : Tagged P m n q σ) (i : Fin B)
    (j : Slot q) (b : Bool) (pool : Index m q h → P.PK)
    (w : Plain.Reserve P n m q h) (aux : P.PK) (vs : Fin h → Version P)
    (d : Fin h → Bits n) (v : Input P n m q h)

def candidate (s : Fin L) : Tick Bool :=
  let a := V.build s
  if a.value.row j then
    let t := replay a.value hh g fill k pad T j b v
    let y := (V.check s).run t.value
    ⟨y.value,a.steps+t.steps+y.steps+7⟩
  else ⟨false,a.steps+4⟩

theorem candidate_value (s : Fin L) :
    (candidate V k hh g fill pad T j b v s).value =
      Components.active F k hh g fill (Actor.select T) pad j b s v := by
  change _ = ((F s).mask.row j && (F s).test
    (transcript (F s).mask hh g fill k (Actor.select T) pad j b v))
  simp only [candidate,V.correct,Checker.correct,replay_value]
  cases eq : (F s).mask.row j <;> simp

def one (q h N p c u : Nat) := p + replayCost q h N u + c + 7

theorem candidate_steps (limit : V.Within p c) (acting : Actor.Fits T u) (s : Fin L) :
    (candidate V k hh g fill pad T j b v s).steps ≤ one q h (count m q h) p c u := by
  have a := limit.1 s
  simp only [candidate,one]
  split
  · have log := replay_log (V.build s).value hh g fill k pad T j b v
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a
      (replay_steps _ hh g fill k pad T j b v acting)) (limit.2 s _ log.1 log.2)) 7
  · dsimp only
    omega

def inspect : Tick Bool :=
  let x := load j pool w aux vs d
  let y := C.answer j b i x.value (candidate V k hh g fill pad T j b x.value)
  ⟨y.value,x.steps+y.steps+3⟩

theorem inspect_value :
    (inspect C V k hh g fill pad T i j b pool w aux vs d).value =
      Pack.run R (Components.active F k hh g fill (Actor.select T) pad) j b i
        ⟨pool,w,Function.update (Derived.tags w.1.1.1) j aux,vs,d⟩ := by
  simp only [inspect,load_value]
  exact C.answer_value _ _ _ _ _ _ (candidate_value V k hh g fill pad T j b _)

def cellCost (q h N p c r u : Nat) := inputCost q h + (r+r+one q h N p c u+7) + 3

theorem inspect_steps (cheap : C.Within r) (limit : V.Within p c) (acting : Actor.Fits T u) :
    (inspect C V k hh g fill pad T i j b pool w aux vs d).steps ≤
      cellCost q h (count m q h) p c r u :=
  Nat.add_le_add_right (Nat.add_le_add (load_steps j pool w aux vs d)
    (C.answer_steps j b i _ _ cheap (candidate_steps V k hh g fill pad T j b _ limit acting))) 3

def plainCode : Raw.Machine.Code (Components.original F k R hh fill pad e (A.player (q+1)) i) :=
  fun j b ↦ {
    run := fun pool w vs d ↦ inspect C V k hh (plain e) fill pad (fixed q A) i j b pool w
      (Derived.tags w.1.1.1 j) vs d
    correct := by
      intro pool w vs d
      rw [inspect_value,Function.update_eq_self]
      rfl }

def flexCode : Flex.Machine.Code (Components.exported F k R hh fill pad enc (Actor.select T) i) :=
  fun j b ↦ {
    run := fun pool w aux vs d ↦ inspect C V k hh (derived enc) fill pad T i j b pool w aux vs
      (enc ∘ d)
    correct := fun pool w aux vs d ↦ inspect_value C V k hh (derived enc) fill pad T i
      j b pool w aux vs (enc ∘ d) }

theorem plain_limited (cheap : C.Within r) (limit : V.Within p c) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (plainCode C V k hh fill pad e A i) (cellCost q h (count m q h) p c r u) :=
  fun j b pool w vs d ↦ inspect_steps C V k hh (plain e) fill pad (fixed q A) i j b pool w
    (Derived.tags w.1.1.1 j) vs d cheap limit (fixed_fits acting)

theorem flex_limited (cheap : C.Within r) (limit : V.Within p c) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flexCode C V k hh fill pad enc T i) (cellCost q h (count m q h) p c r u) :=
  fun j b pool w aux vs d ↦ inspect_steps C V k hh (derived enc) fill pad T i j b pool w aux vs
    (enc ∘ d) cheap limit acting

def rawBatch : Raw.Machine.Code (combine (Components.original F k R hh fill pad e (A.player (q+1)))) :=
  mergeRaw (plainCode C V k hh fill pad e A) 0

def flexBatch : Flex.Machine.Code (combine (Components.exported F k R hh fill pad enc (Actor.select T))) :=
  mergeFlex (flexCode C V k hh fill pad enc T) 0

def total (q h N p c r u : Nat) := cellCost q h N p c r u + 8

theorem rawBatch_limited (cheap : C.Within r) (limit : V.Within p c) (acting : A.Within (q+1) u) :
    Raw.Machine.Limited (rawBatch C V k hh fill pad e A) (total q h (count m q h) p c r u) :=
  mergeRaw_steps (V := plainCode C V k hh fill pad e A)
    (fun i ↦ plain_limited C V k hh fill pad e A i cheap limit acting) 0

theorem flexBatch_limited (cheap : C.Within r) (limit : V.Within p c) (acting : Actor.Fits T u) :
    Flex.Machine.Limited (flexBatch C V k hh fill pad enc T) (total q h (count m q h) p c r u) :=
  mergeFlex_steps (V := flexCode C V k hh fill pad enc T)
    (fun i ↦ flex_limited C V k hh fill pad enc T i cheap limit acting) 0

theorem total_poly {q h N p c r u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pc : PolyBound c) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (fun z ↦ total (q z) (h z) (N z) (p z) (c z) (r z) (u z)) :=
  let labels := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  let inputs := (labels.add (fill_poly ph (PolyBound.const 4))).add (PolyBound.const 6)
  let a := ((pp.add (replay_poly pq ph pn pu)).add pc).add (PolyBound.const 7)
  let work := ((pr.add pr).add a).add (PolyBound.const 7)
  ((inputs.add work).add (PolyBound.const 3)).add (PolyBound.const 8)

end Observation

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
