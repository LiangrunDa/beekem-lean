module

public import Proofs.BeeKEM.Security.PhaseCostManySplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter

open Cost (Tick scanBound scan_poly collect collect_steps collect_value someOf someOf_steps)
open Wide.Select.Meter (first first_value first_steps)
open Two.Meter (Matrix read graph graph_value graph_steps fill fill_value fill_steps fillCost fill_poly)

variable {n d i w p : Nat} (G : Matrix n)

def sweep (pos : 0 < d) (child : Vertices n → Tick (Paint n w)) :
    (i : Nat) → Vertices n → Tick (Paint n (i*w+d))
  | 0,s => finish G 0 w pos s
  | i+1,s =>
    let pivot := locate G s d
    match pivot.value with
    | none =>
      let out := finish G (i+1) w pos s
      ⟨out.value,out.steps+(pivot.steps+4)⟩
    | some a =>
      let g := takeBlock G s d a
      let tail := remainder s g.value
      let left := child g.value
      let right := sweep pos child i tail.value
      let out := combine i d g.value left.value right.value
      ⟨out.value,right.steps+(pivot.steps+g.steps+tail.steps+left.steps+out.steps+10)⟩

theorem sweep_value (pos : 0 < d) (child : Vertices n → Tick (Paint n w))
    (i : Nat) (s : Vertices n) :
    (sweep G pos child i s).value = peel (read G) pos (fun g ↦ (child g).value) i s := by
  induction i generalizing s with
  | zero => exact finish_value G 0 w pos s
  | succ i ih =>
    rw [sweep,peel]
    simp only [locate_value]
    cases center (read G) s d <;>
      simp only [finish_value,combine_value,take_value,remainder_value,ih]

def sweepCost (n d i p : Nat) := finishCost n d + i * splitCost n p

theorem sweep_steps (pos : 0 < d) (child : Vertices n → Tick (Paint n w))
    (fast : ∀ s : Vertices n, s.length ≤ n → (child s).steps ≤ p)
    (i : Nat) {s : Vertices n} (len : s.length ≤ n) :
    (sweep G pos child i s).steps ≤ sweepCost n d i p := by
  induction i generalizing s with
  | zero =>
    rw [sweepCost,Nat.zero_mul (splitCost n p),Nat.add_zero]
    exact finish_steps G 0 w pos len
  | succ i ih =>
    rw [sweepCost,Nat.succ_mul i (splitCost n p),← Nat.add_assoc,sweep]
    dsimp only
    cases (locate G s d).value with
    | none =>
      apply Nat.add_le_add ((finish_steps G (i+1) w pos len).trans (Nat.le_add_right _ _))
      have test := locate_steps G len d
      unfold splitCost
      omega
    | some a =>
      have cut := take_small G len d a
      apply Nat.add_le_add (ih (remainder_small len _))
      apply Nat.add_le_add_right _ 10
      apply Nat.add_le_add _ (combine_steps i d cut _ _)
      apply Nat.add_le_add _ (fast _ cut)
      apply Nat.add_le_add _ (remainder_steps len cut)
      exact Nat.add_le_add (locate_steps G len d) (take_steps G len d a)

theorem sweep_poly {n d i p : Nat → Nat} (pn : PolyBound n) (pd : PolyBound d)
    (pi : PolyBound i) (pp : PolyBound p) :
    PolyBound (fun z ↦ sweepCost (n z) (d z) (i z) (p z)) :=
  let out := fill_poly pn (PolyBound.const 5)
  let close := ((low_poly pn pd).add out).add (PolyBound.const 3)
  close.add (pi.mul (split_poly pn pp))

def run (u : Nat) (pos : 0 < u) : (r : Nat) → Vertices n → Tick (Paint n (width r u))
  | 0,_ => fill fun _ ↦ ⟨⟨0,width_pos 0 pos⟩,2⟩
  | r+1,s =>
    let c := sweep G (Nat.pow_pos pos (n := r+1)) (run u pos r) u s
    let out := fill fun x ↦ ⟨Fin.cast (width_step r u).symm (atVertex c.value x),3⟩
    ⟨out.value,c.steps+out.steps+4*(r+1)+6⟩

theorem run_value (u : Nat) (pos : 0 < u) (r : Nat) (s : Vertices n) :
    (run G u pos r s).value = paint u pos (read G) r s := by
  induction r generalizing s with
  | zero => simp only [run,paint,fill_value]
  | succ r ih => simp only [run,paint,fill_value,sweep_value,ih]

def runCost (u n : Nat) : Nat → Nat
  | 0 => fillCost n 2
  | r+1 => sweepCost n (u^(r+1)) u (runCost u n r)+fillCost n 3+4*(r+1)+6

theorem run_steps (u : Nat) (pos : 0 < u) (r : Nat) {s : Vertices n} (len : s.length ≤ n) :
    (run G u pos r s).steps ≤ runCost u n r := by
  induction r generalizing s with
  | zero =>
    rw [run,runCost]
    exact fill_steps fun _ ↦ le_rfl
  | succ r ih =>
    rw [runCost,run]
    apply Nat.add_le_add_right _ 6
    apply Nat.add_le_add_right _ (4*(r+1))
    apply Nat.add_le_add
    · exact sweep_steps G _ _ (fun _ bound ↦ ih bound) u len
    · exact fill_steps fun _ ↦ le_rfl

theorem pow_poly {u : Nat → Nat} (pu : PolyBound u) (r : Nat) :
    PolyBound (fun z ↦ u z ^ r) := by
  induction r with
  | zero => simpa using PolyBound.const 1
  | succ r ih =>
    simp only [Nat.pow_succ]
    exact ih.mul pu

theorem run_poly (r : Nat) {u n : Nat → Nat} (pu : PolyBound u) (pn : PolyBound n) :
    PolyBound (fun z ↦ runCost (u z) (n z) r) := by
  induction r with
  | zero => exact fill_poly pn (PolyBound.const 2)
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

theorem solve_proper {edge : Fin n → Fin n → Bool} (correct : ∀ a b, (E a b).value = edge a b)
    (bound : n ≤ u^(r+1)) (symm : ∀ a b, edge a b = edge b a)
    (existsC : ∃ c : Fin n → Fin (r+1), ∀ a b, edge a b = true → c a ≠ c b)
    (a b : Fin n) (hit : edge a b = true) :
    (solve r u pos E).value[a.val] ≠ (solve r u pos E).value[b.val] := by
  rw [solve_eq r u pos E correct,Vector.getElem_ofFn,Vector.getElem_ofFn]
  exact proper pos bound symm existsC a b hit

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Meter
