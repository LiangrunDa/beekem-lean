import Scratch.BeeKEMPPT.Research.fresh_probability.Composition

namespace BeeKEM.Research.FreshProbability.Circuit

open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Experiment
open scoped BigOperators

noncomputable section

abbrev Cell := Bool → Bool → Bool
abbrev State := Cell × Cell

theorem count_state : Fintype.card State = 256 := by
  simp [State, Cell]

abbrev Blocks (W G : Type) (n : ℕ) := W ⊕ G ⊕ Fin n
abbrev Edges (G : Type) (n : ℕ) := (G × Option Bool) ⊕ Fin n

variable {P : Suite} {w k n : ℕ} {W G : Type}

def point (Z : BitsRead P w k) (p : P.PK) (s : Bits w) (x : Visible P w k) : Cell :=
  fun j d ↦ Z p s x.focus x.root x.tag (if j then x.boxes.2 else x.boxes.1)
    (if d then x.choices.2 else x.choices.1) x.tape

def value (b : Bool) (x : Cell) : ℝ :=
  (if b then -1 else 1) *
    Experiment.contrast (fun j d ↦ if x j d then 1 else 0) (false,true) (false,true)

theorem exact_value (Z : BitsRead P w k) (p : P.PK) (s : Bits w) (x : Visible P w k) :
    value x.label (point Z p s x) = response (scored Z) p s x := rfl

structure Net (P : Suite) (w k n : ℕ) (W G : Type) where
  first : G → W
  second : G → W
  endWire : G → W
  terminal : Fin n → W
  source : Fin w → W
  gate : G → Cell → Cell → Cell
  restrict : P.PK → (Fin n → Visible P w k) → W → Cell → Cell

variable (N : Net P w k n W G)

def Computes (Z : BitsRead P w k) : Prop :=
  ∀ p (x : Fin n → Visible P w k) s, ∃ y : W → Cell,
    (∀ v, N.restrict p x v (y v) = y v) ∧
    (∀ g, y (N.endWire g) = N.gate g (y (N.first g)) (y (N.second g))) ∧
    (∀ i, y (N.terminal i) = point Z p s (x i))

def attached : Edges G n → W
  | .inl (g, some false) => N.first g
  | .inl (g, some true) => N.second g
  | .inl (g, none) => N.endWire g
  | .inr i => N.terminal i

def port : Edges G n → State → Cell
  | .inl (_, some false), u => u.1
  | .inl (_, some true), u => u.2
  | .inl (g, none), u => N.gate g u.1 u.2
  | .inr _, u => u.1

def localScore (x : Fin n → Visible P w k) : Blocks W G n → State → ℝ
  | .inl _, _ => 0
  | .inr (.inl _), _ => 0
  | .inr (.inr i), u => value (x i).label u.1 * (n : ℝ)⁻¹

def tables : Layout P w k n (Blocks W G n) (Edges G n) Cell (fun _ ↦ State) where
  left e := .inl (attached N e)
  right
    | .inl (g, _) => .inr (.inl g)
    | .inr i => .inr (.inr i)
  readLeft p x e _ u := N.restrict p x (attached N e) u.1
  readRight _ _ e _ u := port N e u
  value _ x := localScore x

def pack (y : W → Cell) : Blocks W G n → State
  | .inl v => (y v, y v)
  | .inr (.inl g) => (y (N.first g), y (N.second g))
  | .inr (.inr i) => (y (N.terminal i), y (N.terminal i))

theorem agrees (p : P.PK) (x : Fin n → Visible P w k) (y : W → Cell)
    (onWire : ∀ v, N.restrict p x v (y v) = y v)
    (onGate : ∀ g, y (N.endWire g) = N.gate g (y (N.first g)) (y (N.second g)))
    (e : Edges G n) :
    (tables N).readLeft p x e ((tables N).left e) (pack N y ((tables N).left e)) =
    (tables N).readRight p x e ((tables N).right e) (pack N y ((tables N).right e)) := by
  rcases e with ⟨g,_|(_|_)⟩ | i <;> simp [tables, attached, pack, port, onWire]
  exact onGate g

variable [Fintype W] [Fintype G]

theorem implements (Z : BitsRead P w k) (h : Computes N Z) : Represents (tables N) (scored Z) := by
  intro p s x
  obtain ⟨y, hw, hg, ht⟩ := h p x s
  refine ⟨pack N y, agrees N p x y hw hg, ?_⟩
  unfold reward
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [tables, localScore, pack, ht, exact_value, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_mul, Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_mul_inv]

theorem blocks :
    Fintype.card (Blocks W G n) = Fintype.card W + (Fintype.card G + n) := by
  simp [Blocks]

omit [Fintype W] in
theorem counters :
    Fintype.card (Edges G n × Cell) = (Fintype.card G * 3 + n) * 16 := by
  simp [Edges, Cell]

variable [DecidableEq W] [DecidableEq G]

def replaySource (η : ℝ) (T : ℕ) (p : P.PK) (x : Fin n → Visible P w k)
    (t : Fin T) : Code w :=
  let D := tables N
  let d := incidence D.left D.right (D.readLeft p x) (D.readRight p x)
  let g := D.value p x
  let h := fun v u ↦ -g v u
  let neg := decide (total d g η T < total d h η T)
  let r := states d (if neg then h else g) η t.val
  (neg, fun i ↦ (N.restrict p x (N.source i) (r (.inl (N.source i))).1) false false)

end

noncomputable section

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
    {k n T : ℕ} {W G : Type} [Fintype W] [Fintype G] [DecidableEq W] [DecidableEq G]
    (N : Net (P z) (bits z) k n W G)

def rerun (η : ℝ) (T : ℕ) (p : (P z).PK) (x : Data S z k n)
    (t : Fin T) (s : Fin n → Bool) : Code (bits z) :=
  replaySource N η T p (fun i ↦ ideal S z (x i) (s i)) t

def estimate (η : ℝ) (T : ℕ) :=
  clipped (tables N) η T

variable [NeZero n] [NeZero T] (Z : BitsRead (P z) (bits z) k)

theorem estimate_range (h : Computes N Z)
    (η : ℝ) (he : 0 ≤ η) (p : (P z).PK) (x : Fin n → Visible (P z) (bits z) k) :
    0 ≤ estimate (P := P) (bits := bits) z N η T p x ∧ estimate (P := P) (bits := bits) z N η T p x ≤ 1 :=
  clipped_range (tables N) Z (implements N Z h) η he p x

theorem bound (h : Computes N Z) (η r : ℝ) (he : 0 ≤ η) (hr : 0 < r)
    (pad : PairTape S z) :
    (𝔼 a, |𝔼 x, trueColumn S z (scored Z) a x|) ≤
      2 * ((((bits z : ℝ) + 1) * Real.log 2 + n * (r ^ 2 / 2)) / (r * n) +
        cost S z (estimate (P := P) (bits := bits) z N η T) (trial S z Z) (rerun S z N η T) +
        ∑ j ∈ Finset.range 4, ∑ l ∈ Finset.range n, charge S z (estimate (P := P) (bits := bits) z N η T) j l) +
      Real.sqrt (
        (𝔼 a, 𝔼 x, 𝔼 y, (fairColumn S z (scored Z) a x - fillColumn S z (scored Z) a pad x) *
          fairColumn S z (scored Z) a y) +
        (𝔼 a, 𝔼 x, 𝔼 y, (fillColumn S z (scored Z) a pad x - fairFill S z (scored Z) a pad x) *
          fairColumn S z (scored Z) a y)) :=
  boolean S z Z (tables N) (implements N Z h) (rerun S z N η T) η r he hr pad

end

end BeeKEM.Research.FreshProbability.Circuit

#print axioms BeeKEM.Research.FreshProbability.Circuit.count_state
#print axioms BeeKEM.Research.FreshProbability.Circuit.implements
#print axioms BeeKEM.Research.FreshProbability.Circuit.estimate_range
#print axioms BeeKEM.Research.FreshProbability.Circuit.bound
