module

public import Proofs.BeeKEM.Security.CommonCostPrefixStep
public import Proofs.BeeKEM.Security.CommonPrefixSimulate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open IdealSecret
open Cost (Tick)
open Cost.Exposed (size)

variable {U : Type} {P : Suite} {m q h n : Nat}

def height : Nat → Tree U P → Tick Nat
  | 0, _ => ⟨0,1⟩
  | d+1, .node x _ _ =>
    let z := height d x
    ⟨z.value+1,z.steps+3⟩
  | _+1, _ => ⟨0,2⟩

theorem height_value (d : Nat) (t : Tree U P) :
    (height d t).value = min d t.depth := by
  induction d generalizing t with
  | zero => simp [height]
  | succ d ih =>
    cases t <;> simp only [height,Tree.depth,ih] <;> omega

theorem height_steps (d : Nat) (t : Tree U P) :
    (height d t).steps ≤ d*3+2 := by
  induction d generalizing t with
  | zero => exact (by decide : 1 ≤ 2)
  | succ d ih =>
    cases t with
    | node x =>
      simp only [height]
      have := ih x
      omega
    | _ => simp [height]

variable (a : Stock P m q h) (hh : 0 < h) (fill : P.SK) (g : MapKey P n)

def output (p : Public.Root (User m) P) : Tick (Bits n) :=
  let i := Repeated.slot q p.op
  match a.earlier i with
  | none => ⟨g (a.start p.author).1 fill,12⟩
  | some v =>
    let d := height h p.tree
    let pair := (a.material hh i v).pair d.value
    ⟨g v.2.1.1 pair.2,d.steps+16⟩

theorem output_value (p : Public.Root (User m) P) :
    (output a hh fill g p).value = a.output hh fill g p := by
  simp only [output,Stock.output,height_value,Stock.material]
  cases a.earlier (Repeated.slot q p.op) with
  | none => rfl
  | some v =>
    by_cases short : p.tree.depth < h
    · simp only [min_eq_right short.le,short,↓reduceDIte]
    · simp only [min_eq_left (not_lt.mp short),lt_self_iff_false,short,↓reduceDIte]

theorem output_steps (p : Public.Root (User m) P) :
    (output a hh fill g p).steps ≤ h*3+18 := by
  simp only [output]
  split
  · exact (by decide : 12 ≤ 18).trans (Nat.le_add_left _ _)
  · exact Nat.add_le_add_right (height_steps h p.tree) 16

def respond (ans : Public.Frame (User m) P) : Tick (Response P n m) :=
  match ans.reply with
  | .inl reply => ⟨.inl reply,2⟩
  | .inr none => ⟨.inr none,3⟩
  | .inr (some p) =>
    let msg := output a hh fill g p
    ⟨.inr (some msg.value),msg.steps+4⟩

theorem respond_value (ans : Public.Frame (User m) P) :
    (respond a hh fill g ans).value = (Public.respond (a.output hh fill g) ans).reply := by
  simp only [respond,Public.respond]
  split <;> simp_all [output_value]

theorem respond_steps (ans : Public.Frame (User m) P) :
    (respond a hh fill g ans).steps ≤ h*3+22 := by
  simp only [respond]
  split
  · exact (by decide : 2 ≤ 22).trans (Nat.le_add_left _ _)
  · exact (by decide : 3 ≤ 22).trans (Nat.le_add_left _ _)
  next p _ => exact Nat.add_le_add_right (output_steps a hh fill g p) 4

variable (k : Nat) (s : Public.State (User m) P) (req : Request (User m))

def send : Tick (Option (Stock.Answer P n m)) :=
  let frame := step a hh fill k s req
  if frame.value.2 && a.accepts req frame.value.1 then
    let y := respond a hh fill g frame.value.1
    ⟨some (frame.value.1.state,y.value),frame.steps+y.steps+10⟩
  else ⟨none,frame.steps+10⟩

theorem send_value : (send a hh fill g k s req).value =
    if a.permits hh fill k s req then some (a.send hh fill g k s req) else none := by
  simp only [send,step_value,Stock.permits,Stock.send,respond_value]
  split
  next yes => exact (ite_eq_left yes).symm
  next no => exact (ite_eq_right no).symm

def sendCost (q h N : Nat) := stepCost q N + (h*3+22) + 10

theorem send_steps (room : size s.1 ≤ q+1) :
    (send a hh fill g k s req).steps ≤ sendCost q h (count m q h) := by
  have paid := step_steps a hh fill k s req room
  simp only [send]
  split
  · exact Nat.add_le_add_right (Nat.add_le_add paid (respond_steps a hh fill g _)) 10
  · exact Nat.add_le_add_right (paid.trans (Nat.le_add_right _ _)) 10

theorem send_poly {q h N : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) : PolyBound (fun z ↦ sendCost (q z) (h z) (N z)) :=
  ((step_poly pq pn).add ((ph.mul (PolyBound.const 3)).add
    (PolyBound.const 22))).add (PolyBound.const 10)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
