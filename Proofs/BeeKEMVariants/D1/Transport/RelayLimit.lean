module

public import Proofs.BeeKEMVariants.D1.Transport.FanReady

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Relay

structure Bank where
  count : ℕ
  cap : ℕ
  loads : ℕ → ℕ
  later : View
  prior : View

namespace Bank

variable {B t i : ℕ} {z : Bank}

def base : Bank := ⟨0, 1, fun _ ↦ 0, ∅, ∅⟩

def raise (B : ℕ) (z : Bank) : Bank :=
  if z.count + 1 ≤ B * z.cap * z.cap then z
  else { z with cap := 2 * z.cap, prior := z.later }

def defer (z : Bank) (i : ℕ) := decide (i ∈ z.later ∨ z.cap ≤ z.loads i)

def add (z : Bank) (i : ℕ) : Bank :=
  if z.defer i then
    { z with count := z.count + 1, later := insert i z.later }
  else
    { z with count := z.count + 1, loads := fun j ↦ z.loads j + if j = i then 1 else 0 }

def step (B : ℕ) (z : Bank) (i : ℕ) := (z.raise B).add i

structure Fits (B t : ℕ) (z : Bank) : Prop where
  pos : 0 < z.cap
  high : t ≤ B * z.cap * z.cap
  low : z.cap = 1 ∨ B * z.cap * z.cap < 4 * t
  peak : ∀ j, z.loads j ≤ z.cap
  sum : ∀ s : View, ∑ j ∈ s, z.loads j ≤ z.count
  sub : z.prior ⊆ z.later
  small : z.prior.card + B ≤ B * z.cap
  fresh : ∀ j ∈ z.later \ z.prior, z.cap ≤ z.loads j

theorem initial (B : ℕ) : Fits B base.count base := by
  constructor <;> simp [base]

theorem Fits.blocks (ok : Fits B z.count z) : z.later.card + B ≤ B * (2 * z.cap) := by
  let new := z.later \ z.prior
  have size : new.card * z.cap ≤ B * z.cap * z.cap := by
    calc
      _ = ∑ _j ∈ new, z.cap := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ new, z.loads j := Finset.sum_le_sum ok.fresh
      _ ≤ _ := (ok.sum new).trans ok.high
  have le := Nat.le_of_mul_le_mul_right size ok.pos
  have eq : new.card + z.prior.card = z.later.card := Finset.card_sdiff_add_card_eq_card ok.sub
  have old := ok.small
  rw [Nat.mul_left_comm B 2]
  omega

theorem Fits.raise (ok : Fits B z.count z) (wide : 0 < B) :
    Fits B (z.count + 1) (z.raise B) := by
  unfold Bank.raise
  split
  · rename_i room
    exact ⟨ok.pos, room, ok.low.imp_right (by omega), ok.peak, ok.sum, ok.sub, ok.small, ok.fresh⟩
  · rename_i full
    have pos := ok.pos
    have n := ok.high
    have atLeast : 0 < B * z.cap * z.cap := by positivity
    have twice : B * (2 * z.cap) * (2 * z.cap) = 4 * (B * z.cap * z.cap) := by ring
    refine ⟨by simp; omega, ?_, .inr ?_, ?_, ok.sum, Finset.Subset.refl _, ok.blocks, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · intro j
      exact (ok.peak j).trans (by dsimp only; omega)
    · simp

theorem Fits.add (ok : Fits B (z.count + 1) z) (i : ℕ) : Fits B (z.add i).count (z.add i) := by
  unfold Bank.add
  split
  · rename_i pass
    refine ⟨ok.pos, ok.high, ok.low, ok.peak, ?_, ok.sub.trans (Finset.subset_insert ..),
      ok.small, ?_⟩
    · exact fun s ↦ (ok.sum s).trans (Nat.le_succ _)
    · intro j hj
      obtain ⟨mem, out⟩ := Finset.mem_sdiff.mp hj
      rcases Finset.mem_insert.mp mem with rfl | old
      · simp only [defer, decide_eq_true_eq] at pass
        exact pass.elim (fun m ↦ ok.fresh j (Finset.mem_sdiff.mpr ⟨m, out⟩)) id
      · exact ok.fresh j (Finset.mem_sdiff.mpr ⟨old, out⟩)
  · rename_i hot
    simp only [defer, decide_eq_true_eq, not_or, not_le] at hot
    refine ⟨ok.pos, ok.high, ok.low, ?_, ?_, ok.sub, ok.small, ?_⟩
    · intro j
      dsimp only
      by_cases eq : j = i
      · subst j
        simp only [ite_true]
        exact hot.2
      · simp [eq, ok.peak j]
    · intro s
      dsimp only
      rw [Finset.sum_add_distrib]
      have le : (∑ j ∈ s, if j = i then 1 else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split <;> simp
      exact Nat.add_le_add (ok.sum s) le
    · intro j mem
      exact (ok.fresh j mem).trans (Nat.le_add_right ..)

theorem Fits.step (ok : Fits B z.count z) (wide : 0 < B) (i : ℕ) :
    Fits B (z.step B i).count (z.step B i) := by
  have eq : (z.raise B).count = z.count := by unfold Bank.raise; split <;> rfl
  have checked := ok.raise wide
  rw [← eq] at checked
  exact checked.add i

theorem Fits.run (ok : Fits B z.count z) (wide : 0 < B) (xs : List ℕ) :
    let endBank := xs.foldl (Bank.step B) z
    Fits B endBank.count endBank := by
  induction xs generalizing z with
  | nil => exact ok
  | cons i xs ih => exact ih (ok.step wide i)

theorem step_count (B i : ℕ) (z : Bank) :
    (z.step B i).count = z.count + 1 := by
  unfold Bank.step Bank.add
  have eq : (z.raise B).count = z.count := by unfold Bank.raise; split <;> rfl
  split <;> simp [eq]

theorem count_fold (B : ℕ) (z : Bank) (xs : List ℕ) :
    (xs.foldl (Bank.step B) z).count = z.count + xs.length := by
  induction xs generalizing z with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, ih, step_count, List.length_cons]
    omega

theorem online (wide : 0 < B) (xs : List ℕ) :
    let out := xs.foldl (Bank.step B) base
    (∀ i, out.loads i ≤ out.cap) ∧ out.later.card + B ≤ B * (2 * out.cap) ∧
      (out.cap = 1 ∨ B * out.cap * out.cap < 4 * xs.length) := by
  have ok := (initial B).run wide xs
  have low := ok.low
  simpa only [count_fold, show base.count = 0 from rfl, Nat.zero_add] using
    And.intro ok.peak (And.intro ok.blocks low)

end Bank
end Proofs.BeeKEM.Variants.C1.Head.Relay
