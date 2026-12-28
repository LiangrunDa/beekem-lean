module

public import Proofs.BeeKEM.Security.PhaseLearningManyExact
public import Proofs.BeeKEM.Security.PhaseCostMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact.Meter

open Cost (Tick scanBound scan_poly)
open Two.Meter (Matrix read graph graph_value graph_steps fill fill_value fill_steps fillCost fill_poly)
open Many.Meter (member member_value member_steps sweep sweep_value sweepCost sweep_steps
  sweep_poly pow_poly)

variable {n p : Nat} (G : Matrix n)

def flags (s : Vertices n) : Tick (Vector Bool n) := fill (member s)

def test (f : Vector Bool n) (a b : Fin n) : Tick Bool :=
  ⟨f[a.val] && f[b.val] && read G a b,7⟩

theorem test_value (s : Vertices n) (a b : Fin n) :
    (test G (flags s).value a b).value = induced (read G) s a b := by
  simp [flags,fill_value,test,member_value,induced]

def base (u : Nat) (s : Vertices n) : Tick (Paint n (width 0 u)) :=
  let f := flags s
  let c := Two.Meter.solve (test G f.value)
  let out := fill fun x ↦ ⟨Fin.cast (width_zero u).symm (atVertex c.value x),3⟩
  ⟨out.value,f.steps+c.steps+out.steps+4⟩

theorem base_value (u : Nat) (pos : 0 < u) (s : Vertices n) :
    (base G u s).value = paint u pos (read G) 0 s := by
  simp only [base,Two.Meter.solve_eq _ (test_value G s),paint,fill_value,atVertex,
    Vector.getElem_ofFn]

def baseCost (n : Nat) := fillCost n (scanBound n 2)+Two.Meter.price n 7+fillCost n 3+4

theorem base_steps (u : Nat) {s : Vertices n} (len : s.length ≤ n) :
    (base G u s).steps ≤ baseCost n := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact fill_steps (member_steps len)
    · exact Two.Meter.solve_steps _ fun _ _ ↦ le_rfl
  · exact fill_steps fun _ ↦ le_rfl

theorem base_poly {n : Nat → Nat} (pn : PolyBound n) :
    PolyBound (fun z ↦ baseCost (n z)) :=
  let flags := fill_poly pn (scan_poly pn (PolyBound.const 2))
  let two := Two.Meter.price_poly pn (PolyBound.const 7)
  ((flags.add two).add (fill_poly pn (PolyBound.const 3))).add (PolyBound.const 4)

def run (u : Nat) (pos : 0 < u) : (r : Nat) → Vertices n → Tick (Paint n (width r u))
  | 0,s => base G u s
  | r+1,s =>
    let c := Many.Meter.sweep G (Nat.pow_pos pos (n := r+1)) (run u pos r) u s
    let out := fill fun x ↦ ⟨Fin.cast (width_step r u).symm (atVertex c.value x),3⟩
    ⟨out.value,c.steps+out.steps+4*(r+1)+6⟩

theorem run_value (u : Nat) (pos : 0 < u) (r : Nat) (s : Vertices n) :
    (run G u pos r s).value = paint u pos (read G) r s := by
  induction r generalizing s with
  | zero => exact base_value G u pos s
  | succ r ih => simp only [run,paint,fill_value,sweep_value,ih]

def runCost (u n : Nat) : Nat → Nat
  | 0 => baseCost n
  | r+1 => sweepCost n (u^(r+1)) u (runCost u n r)+fillCost n 3+4*(r+1)+6

theorem run_steps (u : Nat) (pos : 0 < u) (r : Nat) {s : Vertices n} (len : s.length ≤ n) :
    (run G u pos r s).steps ≤ runCost u n r := by
  induction r generalizing s with
  | zero => exact base_steps G u len
  | succ r ih =>
    rw [runCost,run]
    apply Nat.add_le_add_right _ 6
    apply Nat.add_le_add_right _ (4*(r+1))
    apply Nat.add_le_add
    · exact sweep_steps G _ _ (fun _ bound ↦ ih bound) u len
    · exact fill_steps fun _ ↦ le_rfl

theorem run_poly (r : Nat) {u n : Nat → Nat} (pu : PolyBound u) (pn : PolyBound n) :
    PolyBound (fun z ↦ runCost (u z) (n z) r) := by
  induction r with
  | zero => exact base_poly pn
  | succ r ih =>
    have layer := sweep_poly pn (pow_poly pu (r+1)) pu ih
    exact ((layer.add (fill_poly pn (PolyBound.const 3))).add
      (PolyBound.const (4*(r+1)))).add (PolyBound.const 6)

variable (r u : Nat) (pos : 0 < u) (E : Fin n → Fin n → Tick Bool)

def solve : Tick (Paint n (width r u)) :=
  let a := graph E
  let c := run a.value u pos r (List.finRange n)
  ⟨c.value,a.steps+c.steps+3*n+5⟩

theorem solve_value :
    (solve r u pos E).value = Vector.ofFn (color r u pos n (fun a b ↦ (E a b).value)) := by
  ext j
  simp [solve,run_value,graph_value,color,atVertex]

theorem solve_eq {edge : Fin n → Fin n → Bool} (correct : ∀ a b, (E a b).value = edge a b) :
    (solve r u pos E).value = Vector.ofFn (color r u pos n edge) := by
  simp only [solve_value,correct]

def price (r u n p : Nat) := fillCost n (fillCost n p)+runCost u n r+3*n+5

theorem solve_steps (edge : ∀ a b, (E a b).steps ≤ p) :
    (solve r u pos E).steps ≤ price r u n p :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (graph_steps E edge)
    (run_steps _ u pos r List.length_finRange.le)) _) _

theorem price_poly (r : Nat) {u n p : Nat → Nat} (pu : PolyBound u)
    (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ price r (u z) (n z) (p z)) :=
  let matrix := fill_poly pn (fill_poly pn pp)
  ((matrix.add (run_poly r pu pn)).add ((PolyBound.const 3).mul pn)).add (PolyBound.const 5)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact.Meter
