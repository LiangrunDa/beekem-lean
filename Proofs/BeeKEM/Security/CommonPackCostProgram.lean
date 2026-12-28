module

public import Proofs.BeeKEM.Security.CommonPackCostTranscript
public import Proofs.BeeKEM.Security.CommonPackProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

variable {P : Suite} {σ : Type} {n m q h k L M B p u r : Nat}
    {R : Decoder P n m q h L B} {J : Design m q k L M}
    (C : Locator R) (V : Program J) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (pad : Bits n) (A : Tagged P m n q σ) (j : Slot q) (b : Bool) (i : Fin B)
    (v : Input P n m q h)

namespace Locator

variable (test : Fin L → Tick Bool)

def answer : Tick Bool :=
  let choice := C.solve j b i v
  match choice.value with
  | none => ⟨false,choice.steps+3⟩
  | some s =>
    let group := C.group j b s
    if group.value = i then
      let y := test s
      ⟨y.value,choice.steps+group.steps+y.steps+7⟩
    else ⟨false,choice.steps+group.steps+6⟩

theorem answer_value (F : Test P n m q h L) (correct : ∀ s, (test s).value = F j b s v) :
    (C.answer j b i v test).value = Pack.run R F j b i v := by
  simp only [answer,C.solve_value,Pack.run]
  cases R.solve j b i v with
  | none => rfl
  | some s =>
    by_cases eq : R.group j b s = i <;> simp [C.group_value,eq,correct]

theorem answer_steps (cheap : C.Within r) (cost : ∀ s, (test s).steps ≤ p) :
    (C.answer j b i v test).steps ≤ r+r+p+7 := by
  have first := cheap.solve j b i v
  simp only [answer]
  split
  · change (C.solve j b i v).steps+3 ≤ _
    omega
  · rename_i s _
    have code := cheap.group j b s
    split
    · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add first code) (cost s)) 7
    · dsimp only
      omega

theorem none_steps (absent : R.solve j b i v = none) :
    (C.answer j b i v test).steps = (C.solve j b i v).steps+3 := by
  simp only [answer,C.solve_value,absent]

theorem hit_steps {s : Fin L} (found : R.solve j b i v = some s) (member : R.group j b s = i) :
    (C.answer j b i v test).steps =
      (C.solve j b i v).steps+(C.group j b s).steps+(test s).steps+7 := by
  simp only [answer,C.solve_value,C.group_value,found,member,↓reduceIte]

end Locator

def candidate (s : Fin L) : Tick Bool :=
  let a := V.build s
  if a.value.row j then
    let t := replay a.value hh g fill k pad A j b v
    let y := (V.checked s).run t.value
    ⟨y.value,a.steps+t.steps+y.steps+7⟩
  else ⟨false,a.steps+4⟩

theorem candidate_value (s : Fin L) :
    (candidate V hh g fill pad A j b v s).value =
      active J hh g fill (Actor.select A) pad j b s v := by
  simp only [candidate,Program.build_value,active_eq]
  cases eq : (J.mask s).row j <;> simp [Checker.correct,replay_value]

theorem off_steps {s : Fin L} (off : (J.mask s).row j = false) :
    (candidate V hh g fill pad A j b v s).steps = (V.build s).steps+4 := by
  simp only [candidate,Program.build_value,off,Bool.false_eq_true,↓reduceIte]

def oneCost (q h N p u : Nat) := p + replayCost q h N u + Program.last q p + 7

theorem candidate_steps (limit : V.Within p) (acting : Actor.Fits A u) (s : Fin L) :
    (candidate V hh g fill pad A j b v s).steps ≤ oneCost q h (count m q h) p u := by
  have a := limit.build s
  simp only [candidate,oneCost]
  split
  · have log := replay_log (V.build s).value hh g fill k pad A j b v
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a
      (replay_steps _ hh g fill k pad A j b v acting)) (V.checked_within limit s _ log.1 log.2)) 7
  · dsimp only
    omega

def evaluate : Tick Bool :=
  C.answer j b i v (candidate V hh g fill pad A j b v)

theorem evaluate_value :
    (evaluate C V hh g fill pad A j b i v).value =
      Pack.run R (active J hh g fill (Actor.select A) pad) j b i v :=
  C.answer_value j b i v _ _ (candidate_value V hh g fill pad A j b v)

def work (q h N p r u : Nat) := r + r + oneCost q h N p u + 7

theorem evaluate_steps (cheap : C.Within r) (limit : V.Within p) (acting : Actor.Fits A u) :
    (evaluate C V hh g fill pad A j b i v).steps ≤ work q h (count m q h) p r u :=
  C.answer_steps j b i v _ cheap (candidate_steps V hh g fill pad A j b v limit acting)

theorem work_poly {q h N p r u : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pp : PolyBound p) (pr : PolyBound r) (pu : PolyBound u) :
    PolyBound (fun z ↦ work (q z) (h z) (N z) (p z) (r z) (u z)) :=
  let seven := PolyBound.const 7
  let len := pq.add (PolyBound.const 1)
  let test := (((Cost.check_poly len len).add (PolyBound.const 2)).add pp).add (PolyBound.const 1)
  let one := ((pp.add (replay_poly pq ph pn pu)).add test).add seven
  ((pr.add pr).add one).add seven

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Meter
