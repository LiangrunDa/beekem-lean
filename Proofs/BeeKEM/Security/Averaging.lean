module

public import Proofs.BeeKEM.Security.Indistinguishability

@[expose] public section

namespace Proofs.BeeKEM.Security

namespace Averaging

open Finset

variable {A B C : Type*}

inductive Slot (A : Type*) where
  | idle
  | run (program : A) (invert : Bool)

def Slot.play (call : A → Bool) : Slot A → Bool
  | .idle => false
  | .run a invert => if invert then !(call a) else call a

noncomputable def prob (H : A → Bool → ℝ) : Slot A → Bool → ℝ
  | .idle, _ => 0
  | .run a invert, b => Hybrid.output invert (H a b)

noncomputable def delta (H : A → Bool → ℝ) (s : Slot A) : ℝ :=
  prob H s true - prob H s false

@[simp] theorem delta_idle (H : A → Bool → ℝ) : delta H .idle = 0 := sub_self _

inductive Matches (H : A → Bool → ℝ) : Slot A → ℝ → ℝ → Prop where
  | idle (p : ℝ) : Matches H .idle p p
  | run (a : A) (world invert : Bool) {p q : ℝ}
      (left : H a world = Hybrid.output invert p)
      (right : H a (!world) = Hybrid.output invert q) :
      Matches H (.run a (if world then invert else !invert)) p q

theorem Matches.signed {H : A → Bool → ℝ} {s : Slot A} {p q : ℝ}
    (h : Matches H s p q) : delta H s = p - q := by
  cases h with
  | idle => simp
  | run a w b h₁ h₂ =>
    cases w <;> cases b <;> simp_all [delta, prob, Hybrid.output]

structure Row (A : Type*) where
  forward : Nat → Slot A
  backward : Nat → Slot A

abbrev Plan (A : Type*) := Nat → Row A

def Row.slot (r : Row A) (L h j : Nat) : Slot A :=
  if j < L then
    if j < h then r.forward j else .idle
  else
    if j - L < h then r.backward (j - L) else .idle

variable {H : B → Bool → ℝ} {E : C → Bool → ℝ} {c L d : Nat} {p q : ℝ}

private theorem padded_sum (H : A → Bool → ℝ) (r : Nat → Slot A) (le : d ≤ L) :
    (∑ j ∈ range L, delta H (if j < d then r j else .idle)) =
      ∑ j ∈ range d, delta H (r j) := by
  have sub : (range L).filter (· < d) = range d := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  simp only [apply_ite (delta H), delta_idle, ← sum_filter, sub]

theorem Row.sum (H : A → Bool → ℝ) (r : Row A) (le : d ≤ L) :
    (∑ j ∈ range (2*L), delta H (r.slot L d j)) =
      (∑ j ∈ range d, delta H (r.forward j)) + ∑ j ∈ range d, delta H (r.backward j) := by
  rw [two_mul, sum_range_add, ← padded_sum H r.forward le, ← padded_sum H r.backward le]
  congr 1
  · exact sum_congr rfl fun j hj ↦ by simp [slot, mem_range.mp hj]
  · exact sum_congr rfl fun j _ ↦ by simp [slot]

inductive Path (H : B → Bool → ℝ) (E : C → Bool → ℝ) (u : Row B) (v : Row C) :
    Nat → ℝ → ℝ → Prop where
  | zero (p : ℝ) : Path H E u v 0 p p
  | layers (m : Nat) (f g b a : Nat → ℝ)
      (forward : ∀ j < m+1, Matches H (u.forward j) (f j) (g j) ∧
        Matches E (v.forward j) (g j) (f (j+1)))
      (root : Matches H (u.backward m) (f (m+1)) (b m))
      (spare : v.backward m = .idle)
      (backward : ∀ j < m, Matches E (v.backward j) (b (j+1)) (a j) ∧
        Matches H (u.backward j) (a j) (b j)) :
      Path H E u v (m+1) (f 0) (b 0)

theorem Path.signed {u : Row B} {v : Row C} (path : Path H E u v d p q) (le : d ≤ L) :
    p - q = (∑ j ∈ range (2*L), delta H (u.slot L d j)) +
      ∑ j ∈ range (2*L), delta E (v.slot L d j) := by
  rw [u.sum H le, v.sum E le, add_add_add_comm, ← sum_add_distrib, ← sum_add_distrib]
  cases path with
  | zero => simp
  | layers m f g b a forward root spare backward =>
    have fw : (∑ j ∈ range (m+1), (delta H (u.forward j) + delta E (v.forward j))) =
        f 0 - f (m+1) := by
      rw [← sum_range_sub' f (m+1)]
      refine sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hl, hr⟩ := forward j (mem_range.mp hj)
      rw [hl.signed, hr.signed]
      ring
    have bw : (∑ j ∈ range m, (delta H (u.backward j) + delta E (v.backward j))) =
        b m - b 0 := by
      rw [← sum_range_sub b m]
      refine sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hl, hr⟩ := backward j (mem_range.mp hj)
      rw [hl.signed, hr.signed]
      ring
    rw [fw, sum_range_succ, bw, root.signed, spare, delta_idle]
    ring

def play (c L : Nat) (h : Nat → Nat) (u : Plan A) (call : A → Bool) (i j : Nat) : Bool :=
  if i < c ∧ j < 2*L then ((u i).slot L (h i) j).play call else false

noncomputable def uniform (H : A → Bool → ℝ) (c L : Nat) (h : Nat → Nat) (u : Plan A)
    (b : Bool) : ℝ :=
  (∑ i ∈ range c, ∑ j ∈ range (2*L), prob H ((u i).slot L (h i) j) b) / (2 * (c : ℝ) * L)

theorem uniform_zero (H : A → Bool → ℝ) (h : Nat → Nat) (u : Plan A) (b : Bool)
    (zero : c = 0 ∨ L = 0) : uniform H c L h u b = 0 := by
  rcases zero with rfl | rfl <;> simp [uniform]

theorem uniform_signed (H : A → Bool → ℝ) (c L : Nat) (h : Nat → Nat) (u : Plan A) :
    2 * (c : ℝ) * L * (uniform H c L h u true - uniform H c L h u false) =
      ∑ i ∈ range c, ∑ j ∈ range (2*L), delta H ((u i).slot L (h i) j) := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hl : L = 0
  · simp [hl]
  have nz : 2 * (c : ℝ) * L ≠ 0 := by positivity
  rw [uniform, uniform, ← sub_div, mul_div_cancel₀ _ nz]
  simp only [delta, sum_sub_distrib]

variable {h : Nat → Nat} {u : Plan B} {v : Plan C} {F : (Nat → Bool) → ℝ}

theorem signed_eq (lim : Hybrid.Limited F c)
    (sim : ∀ i < c, h i ≤ L ∧ Path H E (u i) (v i) (h i)
      (Hybrid.single F i true) (Hybrid.single F i false)) :
    F (fun _ ↦ true) - F (fun _ ↦ false) = 2 * (c : ℝ) * L *
      ((uniform H c L h u true - uniform H c L h u false) +
        (uniform E c L h v true - uniform E c L h v false)) := by
  rw [← Hybrid.mixed_first F, ← lim.last, ← sum_range_sub' (Hybrid.mixed F) c, mul_add,
    uniform_signed, uniform_signed, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨le, path⟩ := sim i (mem_range.mp hi)
  rw [← Hybrid.single_true, ← Hybrid.single_false]
  exact path.signed le

theorem bound (lim : Hybrid.Limited F c)
    (sim : ∀ i < c, h i ≤ L ∧ Path H E (u i) (v i) (h i)
      (Hybrid.single F i true) (Hybrid.single F i false)) :
    |F (fun _ ↦ true) - F (fun _ ↦ false)| ≤ 2 * (c : ℝ) * L *
      (Hybrid.gap (uniform H c L h) u + Hybrid.gap (uniform E c L h) v) := by
  rw [signed_eq lim sim, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c * L)]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)

end Averaging

namespace Game

open MeasureTheory Averaging

variable {U Ω S R : Type} [MeasurableSpace Ω] {B C : Type*}
  {G : Game U Ω S R} {A : Player U R} {μ : Measure Ω} {κ c n : Nat}
  {H : B → Bool → ℝ} {E : C → Bool → ℝ} {h : Nat → Nat} {u : Averaging.Plan B} {v : Averaging.Plan C}

def AveragedPaths (G : Game U Ω S R) (μ : Measure Ω) (A : Player U R) (κ c n : Nat)
    (H : B → Bool → ℝ) (E : C → Bool → ℝ) (h : Nat → Nat) (u : Averaging.Plan B) (v : Averaging.Plan C) : Prop :=
  ∀ i < c, h i ≤ Nat.clog 2 (n+2) ∧
    Path H E (u i) (v i) (h i) (Hybrid.single (G.cutOutput μ A c κ) i true)
      (Hybrid.single (G.cutOutput μ A c κ) i false)

theorem AveragedPaths.of_challenged {P : Suite} [DecidableEq U]
    (budget : G.Budget A c n) (hk : 1 ≤ κ)
    (paths : ∀ i < c,
      Path H E (u i) (v i) (h i) (Hybrid.single (G.cutOutput μ A c κ) i true)
        (Hybrid.single (G.cutOutput μ A c κ) i false))
    (lengths : ∀ i < c, h i = 0 ∨
      ∃ (b : Bool) (ω : Ω) (N : Network U P) (K : Keys P), ∃ ops s j patch,
        Challenged (G.run A κ (fun _ ↦ b) ω) i N K ops s j patch ∧
          h i = patch.layers.length) :
    G.AveragedPaths μ A κ c n H E h u v := by
  intro i hi
  refine ⟨?_, paths i hi⟩
  rcases lengths i hi with he | ⟨b, ω, _, _, _, _, _, _, hc, he⟩
  · exact he.trans_le (Nat.zero_le _)
  · exact he.trans_le (hc.length_le (budget κ hk b ω).2)

theorem averaged_signed (budget : G.Budget A c n) (hk : 1 ≤ κ)
    (sim : G.AveragedPaths μ A κ c n H E h u v) :
    let L := Nat.clog 2 (n+2)
    G.outputProb μ A κ true (fun _ ↦ true) - G.outputProb μ A κ true (fun _ ↦ false) =
      2 * (c : ℝ) * L * ((uniform H c L h u true - uniform H c L h u false) +
        (uniform E c L h v true - uniform E c L h v false)) := by
  dsimp only
  rw [← cut_constant budget hk, ← cut_constant budget hk false]
  exact signed_eq cut_limited sim

theorem averaged_ki (budget : G.Budget A c n) (hk : 1 ≤ κ)
    (sim : G.AveragedPaths μ A κ c n H E h u v) :
    G.ki μ A κ ≤ 2 * (c : ℝ) * (Nat.clog 2 (n+2) : ℝ) *
      (Hybrid.gap (uniform H c (Nat.clog 2 (n+2)) h) u +
        Hybrid.gap (uniform E c (Nat.clog 2 (n+2)) h) v) := by
  rw [ki, ← cut_constant budget hk, ← cut_constant budget hk false]
  exact Averaging.bound cut_limited sim

end Game

end Proofs.BeeKEM.Security
