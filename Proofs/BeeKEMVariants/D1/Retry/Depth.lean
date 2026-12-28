module

public import Proofs.BeeKEMVariants.D1.Retry.Expand
public import Proofs.BeeKEMVariants.D1.Leaves

/-! The stopping hypothesis of the terminal expansion is a property
of the actual heap at the selected session. -/

@[expose] public section

namespace BeeKEMVariants.Dynamic.Replay
open Heap

variable {B : ℕ} {α : Type} (T : Tree B α)

def Fits (d : Env B α) : ℕ → Child B → Prop
  | 0, c => c.inner = none
  | h+1, c => ∀ a, c.inner = some a → ∀ r, Fits d h (T.edge r a d)

theorem finish_of_fits (h : ℕ) (sel : Select B α)
    (cert : ∀ x b, sel (plain x) = some b → Fits T (plain x) h (.fork b)) :
    Stops T h sel := by
  induction h generalizing sel with
  | zero =>
    intro x
    cases h : sel (plain x) with
    | none => rfl
    | some b => exact cert x b h
  | succ h ih =>
    intro r
    apply ih
    intro x a eq
    unfold down at eq
    cases e : sel (plain x) with
    | none => simp [e] at eq
    | some b =>
      rw [e, Option.bind_some] at eq
      have ok := cert x b e b rfl r
      cases f : T.edge r b (plain x) with
      | fork j =>
        rw [f] at ok
        have : j = a := Option.some.inj (f ▸ eq : (Child.fork j).inner = some a)
        exact this ▸ ok
      | _ => simp [f,Child.inner] at eq

def ptr : Node (Fin B) → Child B
  | .leaf a => .leaf a
  | .fork a _ _ => .fork a

def Points (t : Layout (Fin B)) (n : ℕ) (d : Env B α) : Prop :=
  (∀ j ∈ leaves n, ∃ a, t j = .leaf a) ∧
  (∀ i ∈ parents n, ∃ a, t i = .fork a (t (2*i)) (t (2*i+1)) ∧
    T.edge false a d = ptr (t (2*i)) ∧ T.edge true a d = ptr (t (2*i+1)))

variable {t : Layout (Fin B)} {n : ℕ} {d : Env B α}

theorem Points.wired (p : Points T t n d) : Wired n t := by
  intro i hi
  obtain ⟨a,e,_⟩ := p.2 i hi
  exact ⟨a,e⟩

theorem skip (h : ℕ) : Fits T d h .skip := by
  cases h <;> simp [Fits,Child.inner]

theorem leaf (h : ℕ) (a : Fin B) : Fits T d h (.leaf a) := by
  cases h <;> simp [Fits,Child.inner]

theorem Points.bound (p : Points T t n d) (h i : ℕ) (hi : 0 < i) (lt : i < 2*n)
    (enough : n ≤ i * 2^h) : Fits T d h (ptr (t i)) := by
  induction h generalizing i with
  | zero =>
    simp only [pow_zero, mul_one] at enough
    obtain ⟨a,e⟩ := p.1 i (leaf_iff.mpr ⟨enough,lt⟩)
    rw [e]
    exact leaf T 0 a
  | succ h ih =>
    by_cases j : n ≤ i
    · obtain ⟨a,e⟩ := p.1 i (leaf_iff.mpr ⟨j,lt⟩)
      rw [e]
      exact leaf T _ a
    obtain ⟨a,e,f,g⟩ := p.2 i (Finset.mem_Ico.mpr ⟨hi,by omega⟩)
    rw [e, ptr, Fits, Child.inner]
    rintro b eq r
    obtain rfl := Option.some.inj eq
    have base : n ≤ 2*i*2^h := by
      rwa [pow_succ', ← Nat.mul_assoc, Nat.mul_comm i 2] at enough
    cases r
    · rw [f]
      exact ih (2*i) (by omega) (by omega) base
    rw [g]
    exact ih (2*i+1) (by omega) (by omega)
      (base.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))

def Session (M : ℕ) (d : Env B α) (b : Fin B) : Prop :=
  ∃ n t, 0 < n ∧ n ≤ M ∧ Points T t n d ∧
    T.edge false b d = ptr (t 1) ∧ T.edge true b d = .skip

variable {M : ℕ} {b : Fin B}

theorem Session.bound (ok : Session T M d b) :
    Fits T d (Nat.clog 2 M + 1) (.fork b) := by
  obtain ⟨n,t,hn,nm,p,left,right⟩ := ok
  rw [Fits,Child.inner]
  rintro j eq r
  obtain rfl := Option.some.inj eq
  cases r
  · rw [left]
    apply Points.bound T p _ _ (by decide) (by omega)
    rw [one_mul]
    exact nm.trans (Nat.le_pow_clog (by decide) M)
  rw [right]
  exact skip T _

theorem heap_expand [Fintype α] [Nonempty α] (sel : Select B α)
    (F : Score B α) (R : ℕ)
    (cert : ∀ x j, sel (plain x) = some j → Session T M (plain x) j)
    (hf : Bounded F) :
    |gap sel F R - tests T R (Nat.clog 2 M + 1) sel F| ≤
      ((B:ℝ) / ((R:ℝ)+1)) * (tasks (Nat.clog 2 M + 1) : ℝ) :=
  expand T sel F R _ (finish_of_fits T _ sel fun x j e ↦
    Session.bound T (cert x j e)) hf

end BeeKEMVariants.Dynamic.Replay
