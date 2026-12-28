module

public import Proofs.BeeKEMVariants.D1.Wire.EntropyIndex

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Entropy

open Proofs.BeeKEM.Security.IdealSecret Finset
open scoped BigOperators

variable {I J A : Type} {M n b : ℕ} {d : Finset ℕ} {live : Bool}

open scoped Classical in
def assign (g : J → I) (base : I → A) (s : J → A) (i : I) :=
  if h : ∃ j, g j = i then s h.choose else base i

theorem assign_hit {g : J → I} (inj : Function.Injective g)
    (base : I → A) (s : J → A) (j : J) : assign g base s (g j) = s j := by
  have h : ∃ k, g k = g j := ⟨j,rfl⟩
  rw [assign,dite_eq_left h,inj h.choose_spec]

theorem assign_miss {g : J → I} (base : I → A) (s : J → A) {i : I}
    (no : ∀ j, g j ≠ i) : assign g base s i = base i := by
  rw [assign,dite_eq_right (not_exists.mpr no)]

theorem assign_twice (g : J → I) (base : I → A) (s : J → A) :
    assign g (assign g base s) (fun j ↦ base (g j)) = base := by
  funext i
  by_cases h : ∃ j, g j = i
  · rw [assign,dite_eq_left h,h.choose_spec]
  rw [assign,dite_eq_right h,assign,dite_eq_right h]

def pack (keys : Coord M → Bits n) (words : Coord M → Bits b) : Block M n b :=
  fun i ↦ (keys (i,none),words (i,none),fun r ↦ (keys (i,some r),words (i,some r)))

@[simp] theorem seed_pack (keys : Coord M → Bits n) (words : Coord M → Bits b) :
    seed (pack keys words) = keys := by
  funext p
  rcases p with ⟨i,_ | r⟩ <;> rfl

@[simp] theorem word_pack (keys : Coord M → Bits n) (words : Coord M → Bits b) :
    word (pack keys words) = words := by
  funext p
  rcases p with ⟨i,_ | r⟩ <;> rfl

@[simp] theorem pack_block (x : Block M n b) : pack (seed x) (word x) = x := rfl

def fill (x : Block M n b) (s : Sparse d live n b) : Block M n b :=
  pack (assign (seedAt M) (seed x) s.1) (assign (wordAt M) (word x) s.2)

theorem project_fill (shape : ∀ i ∈ d, 0 < i ∧ i < M)
    (x : Block M n b) (s : Sparse d live n b) :
    project d live (fill x s) = s := by
  apply Prod.ext
  · funext i
    simp only [project,fill,seed_pack,assign_hit (seedAt_injective shape)]
  funext i
  simp only [project,fill,word_pack,assign_hit (wordAt_injective M)]

theorem fill_twice (x : Block M n b) (s : Sparse d live n b) :
    fill (fill x s) (project d live x) = x := by
  simp only [fill,seed_pack,word_pack,project,assign_twice,pack_block]

theorem seed_miss (x : Block M n b) (s : Sparse d live n b) {p : Coord M}
    (no : ∀ j : SeedIx d live, seedAt M j ≠ p) :
    seed (fill x s) p = seed x p := by
  rw [fill,seed_pack,assign_miss _ _ no]

theorem word_miss (x : Block M n b) (s : Sparse d live n b) {p : Coord M}
    (no : ∀ j : Fin live.toNat, wordAt M j ≠ p) :
    word (fill x s) p = word x p := by
  rw [fill,word_pack,assign_miss _ _ no]

def trade (shape : ∀ i ∈ d, 0 < i ∧ i < M) :
    Equiv.Perm (Block M n b × Sparse d live n b) :=
  Function.Involutive.toPerm (fun u ↦ (fill u.1 u.2,project d live u.1)) (by
    rintro ⟨x,s⟩
    exact Prod.ext (fill_twice x s) (project_fill shape x s))

private theorem pair_mean {D E : Type} [Fintype D] [Fintype E] (f : D × E → ℝ) :
    (𝔼 a, f a) = 𝔼 d, 𝔼 e, f (d,e) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

theorem trade_mean (d : Finset ℕ) (live : Bool) (shape : ∀ i ∈ d, 0 < i ∧ i < M)
    (f : Block M n b → Sparse d live n b → ℝ) :
    (𝔼 x : Block M n b, 𝔼 s : Sparse d live n b, f (fill x s) (project d live x)) = 𝔼 x, 𝔼 s, f x s := by
  let _ : Fintype (Block M n b) := inferInstance
  let _ : Fintype (Sparse d live n b) := inferInstance
  have eq := Fintype.expect_equiv (trade (n := n) (b := b) (live := live) shape)
    (fun u ↦ f (fill u.1 u.2) (project d live u.1)) (fun u ↦ f u.1 u.2) (fun _ ↦ rfl)
  simpa only [pair_mean] using eq

theorem project_mean (d : Finset ℕ) (live : Bool) (shape : ∀ i ∈ d, 0 < i ∧ i < M)
    (f : Sparse d live n b → ℝ) :
    (𝔼 x : Block M n b, f (project d live x)) = 𝔼 s, f s := by
  simpa only [Fintype.expect_const] using trade_mean d live shape (fun _ s ↦ f s)

theorem fill_mean (d : Finset ℕ) (live : Bool) (shape : ∀ i ∈ d, 0 < i ∧ i < M)
    (f : Block M n b → ℝ)
    (depends : ∀ x y, project d live x = project d live y → f x = f y)
    (base : Block M n b) :
    (𝔼 x, f x) = 𝔼 s : Sparse d live n b, f (fill base s) := by
  rw [← project_mean d live shape (fun s ↦ f (fill base s))]
  exact expect_congr rfl fun x _ ↦ depends x _ (project_fill shape base _).symm

end BeeKEMVariants.Dynamic.D1Wire.Entropy
