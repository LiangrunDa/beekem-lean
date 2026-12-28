module

public import Scratch.BeeKEMPPT.Research.fresh_machine.GateMass

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

abbrev Path := List Bool
abbrev Potential := Path → ℝ

def layer (f : Potential) : ℕ → ℝ
  | 0 => f []
  | i+1 => layer (fun p ↦ f (false::p) + f (true::p)) i

theorem layer_add (f g : Potential) (i : ℕ) :
    layer (fun p ↦ f p + g p) i = layer f i + layer g i := by
  induction i generalizing f g with
  | zero => rfl
  | succ i ih =>
    simp only [layer]
    rw [← ih]
    congr 1 with p
    ring

theorem layer_scale (f : Potential) (c : ℝ) (i : ℕ) :
    layer (fun p ↦ c * f p) i = c * layer f i := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih =>
    simp only [layer]
    rw [← ih]
    congr 1 with p
    ring

theorem layer_le (f g : Potential) (i : ℕ) (h : ∀ p : Path, p.length = i → f p ≤ g p) :
    layer f i ≤ layer g i := by
  induction i generalizing f g with
  | zero => exact h [] rfl
  | succ i ih =>
    rw [layer,layer]
    exact ih _ _ fun p hp ↦ add_le_add (h _ (by simp [hp])) (h _ (by simp [hp]))

theorem layer_eq (f g : Potential) (i : ℕ) (h : ∀ p : Path, p.length = i → f p = g p) :
    layer f i = layer g i :=
  le_antisymm (layer_le f g i fun p hp ↦ (h p hp).le) (layer_le g f i fun p hp ↦ (h p hp).ge)

theorem layer_zero (i : ℕ) : layer (fun _ ↦ 0) i = 0 := by
  induction i with
  | zero => rfl
  | succ i h => simp only [layer,zero_add,h]

theorem layer_nn (f : Potential) (i : ℕ) (h : ∀ p : Path, 0 ≤ f p) : 0 ≤ layer f i := by
  rw [← layer_zero i]
  exact layer_le _ _ _ fun p _ ↦ h p

def drop (f : Potential) (i : ℕ) := layer f i - layer f (i+1)

theorem drop_add (f g : Potential) (i : ℕ) :
    drop (fun p ↦ f p + g p) i = drop f i + drop g i := by
  simp only [drop,layer_add]
  ring

theorem sum_drop (f : Potential) (n : ℕ) :
    ∑ i ∈ range n, drop f i = f [] - layer f n := by
  induction n with
  | zero => simp [layer]
  | succ n ih => rw [sum_range_succ,ih,drop]; ring

structure Mass (n : ℕ) where
  val : Potential
  nn : ∀ p, 0 ≤ val p
  split : ∀ p : Path, p.length < n → val p = val (false::p)+val (true::p)

variable {n : ℕ}

def plus (x y : Mass n) : Mass n where
  val p := x.val p + y.val p
  nn p := add_nonneg (x.nn _) (y.nn _)
  split p hp := by rw [x.split p hp,y.split p hp]; ring

theorem layer_mass (w : Mass n) {i : ℕ} (hi : i ≤ n) :
    layer w.val i = w.val [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [layer, ← ih (Nat.le_of_succ_le hi)]
    exact layer_eq _ _ _ fun p hp ↦ (w.split p (by omega)).symm

abbrev Gate (n : ℕ) := Mass n × Mass n

def entropy (g : Gate n) (p : Path) := cost (g.1.val p) (g.2.val p)

def gain (g : Gate n) (i : ℕ) := drop (entropy g) i

theorem entropy_nn (g : Gate n) (p : Path) : 0 ≤ entropy g p :=
  cost_nonneg (g.1.nn p) (g.2.nn p)

theorem gain_nn (g : Gate n) {i : ℕ} (hi : i < n) : 0 ≤ gain g i := by
  rw [gain,drop,sub_nonneg,layer]
  apply layer_le
  intro p hp
  have r : p.length < n := by omega
  simp only [entropy]
  rw [g.1.split p r,g.2.split p r]
  exact superadd (g.1.nn _) (g.2.nn _) (g.1.nn _) (g.2.nn _)

theorem gain_fixed (g : Gate n) (w : Mass n) (a b : ℝ)
    (ha : ∀ p, g.1.val p = a * w.val p) (hb : ∀ p, g.2.val p = b * w.val p)
    {i : ℕ} (hi : i < n) : gain g i = 0 := by
  have u : entropy g = fun p ↦ cost a b * w.val p := funext fun p ↦ by
    rw [entropy,ha,hb,cost_scale]
  rw [gain,u,drop,layer_scale,layer_scale,layer_mass w hi.le,layer_mass w hi,sub_self]

structure PairLaw (n : ℕ) where
  a : Mass n
  b : Mass n
  c : Mass n
  d : Mass n

variable (L : PairLaw n)

def input : Gate n := (plus L.a L.b,plus L.c L.d)
def output : Gate n := (plus L.a L.c,plus L.b L.d)

def forward (p : Path) := entropy (L.a,L.b) p + entropy (L.c,L.d) p
def backward (p : Path) := entropy (L.a,L.c) p + entropy (L.b,L.d) p

theorem chain :
    (fun p ↦ entropy (input L) p + forward L p) =
      fun p ↦ entropy (output L) p + backward L p :=
  funext fun p ↦ joint_cost (L.a.val p) (L.b.val p) (L.c.val p) (L.d.val p)

theorem increments (i : ℕ) : gain (input L) i + drop (forward L) i =
    gain (output L) i + drop (backward L) i := by
  have h := congrArg (fun f ↦ drop f i) (chain L)
  simpa only [drop_add,gain] using h

theorem forward_nn (p : Path) : 0 ≤ forward L p :=
  add_nonneg (entropy_nn (L.a,L.b) p) (entropy_nn (L.c,L.d) p)

theorem forward_le (p : Path) : forward L p ≤
    ((L.a.val p+L.b.val p)+(L.c.val p+L.d.val p)) * log 2 := by
  rw [add_mul]
  exact add_le_add (ceiling (L.a.nn p) (L.b.nn p)) (ceiling (L.c.nn p) (L.d.nn p))

theorem forward_code (p : Path) {u v w z : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) (hz : 0 < z) (h : u+v=1) (k : w+z=1) :
    forward L p ≤ -(L.a.val p*log u+L.b.val p*log v) -
      (L.c.val p*log w+L.d.val p*log z) :=
  add_le_add (major (L.a.nn p) (L.b.nn p) hu hv h) (major (L.c.nn p) (L.d.nn p) hw hz k)

theorem toll {i : ℕ} (hi : i < n) :
    max (gain (output L) i - gain (input L) i) 0 ≤ drop (forward L) i := by
  refine max_le ?_ ?_
  · have k : 0 ≤ drop (backward L) i := by
      unfold backward
      rw [drop_add]
      exact add_nonneg (gain_nn (L.a,L.c) hi) (gain_nn (L.b,L.d) hi)
    linarith [increments L i]
  · unfold forward
    rw [drop_add]
    exact add_nonneg (gain_nn (L.a,L.b) hi) (gain_nn (L.c,L.d) hi)

theorem capacity_exact :
    ∑ i ∈ range n, max (gain (output L) i - gain (input L) i) 0 ≤
      forward L [] - layer (forward L) n := by
  rw [← sum_drop]
  exact sum_le_sum fun i hi ↦ toll L (mem_range.mp hi)

theorem capacity :
    ∑ i ∈ range n, max (gain (output L) i - gain (input L) i) 0 ≤ forward L [] :=
  (capacity_exact L).trans (sub_le_self _ (layer_nn (forward L) n (forward_nn L)))

end
end BeeKEM.GateFlow
