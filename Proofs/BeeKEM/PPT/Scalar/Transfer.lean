module

public import Proofs.BeeKEM.Security.IdealSecret
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer

open IdealSecret Finset
open scoped BigOperators
variable {P : Suite} {b n : ℕ}

abbrev Addresses (n : ℕ) := Option (Fin n)
abbrev Head (n b : ℕ) := Bits b × (Fin n → Bits b)
abbrev Tail (n b : ℕ) := Fin n → Bits b
abbrev Block (n b : ℕ) := Head n b × Tail n b

def add (d x : Bits b) : Bits b := fun i => Bool.xor (d i) (x i)

theorem add_comm (u v : Bits b) : add u v = add v u := by
  funext i
  simp [add, Bool.xor_comm]

def shift (v x : Tail n b) : Tail n b := fun i => add (v i) (x i)

@[simp] theorem twice (v x : Tail n b) : shift v (shift v x) = x := by
  funext i j
  simp [shift, add]

def perm (v : Tail n b) : Equiv.Perm (Tail n b) :=
  ⟨shift v, shift v, twice v, twice v⟩

theorem fair (v : Tail n b) (g : Tail n b → ℝ) :
    (𝔼 a, g (shift v a)) = 𝔼 a, g a :=
  Fintype.expect_equiv (perm v) _ _ (fun _ => rfl)

abbrev Table (n b : ℕ) := Addresses n → Addresses n → Bits b
abbrev Public (P : Suite) (n : ℕ) := Addresses n → P.PK
abbrev Private (P : Suite) (n : ℕ) := Addresses n → P.SK

def table (e : P.DK ≃ Bits b) (a : Public P n) (t : Private P n) : Table n b :=
  fun i j => e (P.share (a i) (t j))

def pack (c : Table n b) : Block n b :=
  ((c none none, fun i => c (some i) (some i)),
    fun i => add (c none (some i)) (c (some i) none))

theorem symmetric (K : Keys P) (e : P.DK ≃ Bits b) (a f : Public P n) :
    pack (table e a (K.sk ∘ f)) = pack (table e f (K.sk ∘ a)) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [pack, table, Function.comp_apply, K.symmetry (a none) (f none)]
  · funext i
    simp only [pack, table, Function.comp_apply, K.symmetry (a (some i)) (f (some i))]
  · funext i
    simp only [pack, table, Function.comp_apply, K.symmetry (a none) (f (some i)),
      K.symmetry (a (some i)) (f none)]
    rw [add_comm]

abbrev Slot (n : ℕ) := Fin (2*n+1)

def edge (k : Slot n) : Addresses n × Addresses n :=
  if h : k.val = 0 then (none, none)
  else if g : k.val ≤ n then
    let i : Fin n := ⟨k.val-1, by omega⟩
    (some i, some i)
  else (some ⟨k.val-(n+1), by omega⟩, none)

theorem zero (k : Slot n) : edge k = (none, none) ↔ k.val = 0 := by
  unfold edge
  split
  · simp_all
  · split <;> simp_all

theorem diagonal (i : Fin n) (k : Slot n) :
    edge k = (some i, some i) ↔ k.val = i.val + 1 := by
  unfold edge
  split
  · simp_all
  · split
    · simp [Fin.ext_iff]; omega
    · simp; omega

theorem cross (i : Fin n) (k : Slot n) :
    edge k = (some i, none) ↔ k.val = n + 1 + i.val := by
  unfold edge
  split
  · simp; omega
  · split
    · simp; omega
    · simp [Fin.ext_iff]; omega

theorem untouched (i : Fin n) (k : Slot n) :
    edge k ≠ (none, some i) := by
  unfold edge
  split
  · simp
  · split <;> simp

structure Access (P : Suite) {n : ℕ} (k : Slot n) where
  left : ∀ i, i ≠ (edge k).1 → P.SK
  right : ∀ j, j ≠ (edge k).2 → P.SK

def outside (K : Keys P) (a f : Public P n) (k : Slot n) : Access P k where
  left i _ := K.sk (a i)
  right j _ := K.sk (f j)

def rebuild (e : P.DK ≃ Bits b) (a f : Public P n) (k : Slot n)
    (v : Access P k) (y : Bits b) : Table n b :=
  fun i j =>
    if hi : i = (edge k).1 then
      if hj : j = (edge k).2 then y else e (P.share (a i) (v.right j hj))
    else e (P.share (f j) (v.left i hi))

def patch (c : Table n b) (k : Slot n) (y : Bits b) : Table n b :=
  fun i j => if edge k = (i,j) then y else c i j

theorem reconstitute (K : Keys P) (e : P.DK ≃ Bits b) (a f : Public P n)
    (k : Slot n) (y : Bits b) :
    rebuild e a f k (outside K a f k) y = patch (table e a (K.sk ∘ f)) k y := by
  funext i j
  by_cases hi : i = (edge k).1
  · by_cases hj : j = (edge k).2
    · subst i; subst j; simp [rebuild, patch]
    · simp [rebuild, outside, patch, hi, Prod.ext_iff, hj, Ne.symm hj, table]
  · simp [rebuild, outside, patch, Prod.ext_iff, hi, Ne.symm hi, table, K.symmetry (f j) (a i)]

def prior (l : ℕ) (u : Block n b) (c : Table n b) : Block n b :=
  ((if 0 < l then u.1.1 else c none none,
    fun i => if i.val + 1 < l then u.1.2 i else c (some i) (some i)),
    fun i => add (c none (some i))
      (if n + 1 + i.val < l then u.2 i else c (some i) none))

def takeAt (k : Slot n) (u : Block n b) : Bits b :=
  if h : k.val = 0 then u.1.1
  else if g : k.val ≤ n then u.1.2 ⟨k.val-1, by omega⟩
  else u.2 ⟨k.val-(n+1), by omega⟩

theorem take_zero (k : Slot n) (u : Block n b) (h : k.val = 0) :
    takeAt k u = u.1.1 := by
  simp [takeAt, h]

theorem take_diagonal (k : Slot n) (u : Block n b) (i : Fin n)
    (h : k.val = i.val + 1) : takeAt k u = u.1.2 i := by
  simp [takeAt, h, i.isLt]

theorem take_cross (k : Slot n) (u : Block n b) (i : Fin n)
    (h : k.val = n + 1 + i.val) : takeAt k u = u.2 i := by
  have h₁ : k.val ≠ 0 := by omega
  have h₂ : ¬k.val ≤ n := by omega
  simp only [takeAt, dite_eq_right h₁, dite_eq_right h₂]
  simp [h]

theorem patched (k : Slot n) (u : Block n b) (c : Table n b) :
    prior k.val u (patch c k (takeAt k u)) = prior (k.val + 1) u c := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [prior, patch, zero]
    split_ifs <;> first | rfl | apply take_zero; omega | omega
  · funext i
    simp only [prior, patch, diagonal]
    split_ifs <;> first | rfl | apply take_diagonal; omega | omega
  · funext i
    simp only [prior, patch, untouched, ite_false, cross]
    apply congrArg (add (c none (some i)))
    split_ifs <;> first | rfl | apply take_cross; omega | omega

theorem pack_end (c : Table n b) (u : Block n b) :
    prior (2*n+1) u c = (u.1,shift (c none ∘ some) u.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [prior]
  · funext i
    change (if i.val + 1 < 2*n+1 then _ else _) = _
    split <;> first | rfl | omega
  · funext i
    simp only [prior, shift, Function.comp_apply]
    split <;> first | rfl | omega

def body (e : P.DK ≃ Bits b) (a f : Public P n) (k : Slot n)
    (v : Access P k) (u : Block n b) (y : Bits b) : Block n b :=
  prior k.val u (rebuild e a f k v y)

theorem before (K : Keys P) (e : P.DK ≃ Bits b) (a f : Public P n) (k : Slot n)
    (u : Block n b) :
    body e a f k (outside K a f k) u
      (table e a (K.sk ∘ f) (edge k).1 (edge k).2) =
    prior k.val u (table e a (K.sk ∘ f)) := by
  rw [body, reconstitute]
  congr 1
  funext i j
  unfold patch
  split
  · next h => simp [h]
  · rfl

theorem after (K : Keys P) (e : P.DK ≃ Bits b) (a f : Public P n) (k : Slot n)
    (u : Block n b) :
    body e a f k (outside K a f k) u (takeAt k u) =
    prior (k.val+1) u (table e a (K.sk ∘ f)) := by
  rw [body, reconstitute, patched]

def update (k : Slot n) (d : Bits b) (u : Block n b) : Block n b :=
  ((if k.val = 0 then add d u.1.1 else u.1.1,
    fun i => if k.val = i.val+1 then add d (u.1.2 i) else u.1.2 i),
    fun i => if k.val = n+1+i.val then add d (u.2 i) else u.2 i)

@[simp] theorem add_add (d x : Bits b) : add d (add d x) = x := by
  funext i
  simp [add]

theorem twice_update (k : Slot n) (d : Bits b) (u : Block n b) :
    update k d (update k d u) = u := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [update]; split <;> simp
  · funext i; simp only [update]; split <;> simp
  · funext i; simp only [update]; split <;> simp

theorem current (k : Slot n) (d : Bits b) (u : Block n b) :
    takeAt k (update k d u) = add d (takeAt k u) := by
  unfold takeAt
  split
  · next h => simp [update, h]
  · split
    · next h => simp only [update]; split <;> first | rfl | omega
    · next h => simp only [update]; split <;> first | rfl | omega

theorem previous (k : Slot n) (d : Bits b) (u : Block n b) (c : Table n b) :
    prior k.val (update k d u) c = prior k.val u c := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [prior, update]; split_ifs <;> first | rfl | omega
  · funext i; simp only [prior, update]; split_ifs <;> first | rfl | omega
  · funext i; simp only [prior, update]; split_ifs <;> first | rfl | omega

def updatePerm (k : Slot n) (d : Bits b) : Equiv.Perm (Block n b) :=
  ⟨update k d, update k d, twice_update k d, twice_update k d⟩

def translate (x : Bits b) : Equiv.Perm (Bits b) :=
  ⟨add x, add x, add_add x, add_add x⟩

theorem fresh (e : P.DK ≃ Bits b) (a f : Public P n) (k : Slot n) (v : Access P k)
    (g : Block n b → ℝ) :
    (𝔼 u, g (body e a f k v u (takeAt k u))) =
    𝔼 u, 𝔼 y, g (body e a f k v u y) := by
  let r := fun u => g (body e a f k v u (takeAt k u))
  calc
    _ = 𝔼 d : Bits b, 𝔼 u, r (update k d u) := by
      rw [← Fintype.expect_const (ι := Bits b) (𝔼 u, r u)]
      refine expect_congr rfl fun d _ => ?_
      exact (Fintype.expect_equiv (updatePerm k d) _ r (fun _ => rfl)).symm
    _ = 𝔼 u, 𝔼 d : Bits b, r (update k d u) := expect_comm _ _ _
    _ = _ := by
      refine expect_congr rfl fun u _ => ?_
      exact Fintype.expect_equiv (translate (takeAt k u)) _ _ (fun d => by
        simp only [r, body, current, previous]
        rw [add_comm d]
        rfl)

theorem uniform_product {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℝ) :
    (𝔼 z, g z) = 𝔼 x, 𝔼 y, g (x,y) := by
  simpa using Finset.expect_product univ univ g

theorem ends (c : Table n b) (g : Block n b → ℝ) :
    (𝔼 u, g (prior 0 u c)) - (𝔼 u, g (prior (2*n+1) u c)) =
    g (pack c) - 𝔼 u, g u := by
  have h (u : Block n b) : prior 0 u c = pack c := by simp [prior, pack]
  simp_rw [h, pack_end, Fintype.expect_const]
  congr 1
  rw [uniform_product, uniform_product g]
  exact expect_congr rfl fun head _ => fair (c none ∘ some) (fun t => g (head, t))

theorem key_transfer (K : Keys P) (e : P.DK ≃ Bits b) (a f : Public P n)
    (g : Block n b → ℝ) :
    g (pack (table e a (K.sk ∘ f))) - (𝔼 u, g u) =
      ∑ k : Slot n,
        ((𝔼 u, g (body e a f k (outside K a f k) u
            (table e a (K.sk ∘ f) (edge k).1 (edge k).2))) -
         𝔼 u, 𝔼 y, g (body e a f k (outside K a f k) u y)) := by
  let r := fun i => 𝔼 u, g (prior i u (table e a (K.sk ∘ f)))
  calc
    _ = r 0 - r (2*n+1) := (ends _ g).symm
    _ = ∑ i ∈ range (2*n+1), (r i - r (i+1)) := (sum_range_sub' r _).symm
    _ = ∑ k : Slot n, (r k.val - r (k.val+1)) :=
      (Fin.sum_univ_eq_sum_range (fun i => r i - r (i+1)) _).symm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      rw [← fresh e a f k (outside K a f k) g]
      simp only [r, before, after]

theorem independent_record {C : Type} (header : Head n b → C)
    (record : Tail n b) (g : C → Tail n b → ℝ) :
    (𝔼 v : Block n b, g (header v.1) (shift v.2 record)) =
     𝔼 h, 𝔼 t, g (header h) t := by
  rw [uniform_product]
  refine expect_congr rfl fun h _ => ?_
  have hcom (t : Tail n b) : shift t record = shift record t :=
    funext fun _ => add_comm _ _
  simp only [hcom]
  exact fair record (g (header h))

theorem head_first (g : Bits b → ℝ) (n : ℕ) :
    (𝔼 v : Block n b, g v.1.1) = 𝔼 y, g y := by
  rw [uniform_product]
  simp only [Fintype.expect_const]
  rw [uniform_product]
  simp only [Fintype.expect_const]

structure Seed (P : Suite) (D N : ℕ) where
  old : Fin N → P.PK × P.SK
  focus : Fin D → P.PK × P.SK
  coin : Fin D → P.PK → P.Coins

structure Packet (P : Suite) (D N : ℕ) where
  old : Fin N → P.PK × P.SK
  focus : Fin D → P.PK
  cells : Fin D → Fin N → P.CT

variable {D N : ℕ}

def row (s : Seed P D N) (m : P.SK) : Packet P D N where
  old := s.old
  focus j := (s.focus j).1
  cells j i :=
    let a := (s.old i).1
    let msg := if h : j.val + 1 < D then (s.focus ⟨j.val+1,h⟩).2 else m
    P.enc (P.share a (s.focus j).2) msg (s.coin j a)

theorem reuse (s : Seed P D N) (m : P.SK) (j : Fin D) (i i' : Fin N)
    (h : (s.old i).1 = (s.old i').1) :
    (row s m).cells j i = (row s m).cells j i' := by simp [row, h]

abbrev Cipher (P : Suite) (n b : ℕ) := (Addresses n → P.CT) × Tail n b

def getHead (h : Head n b) : Addresses n → Bits b
  | none => h.1
  | some i => h.2 i

def enclose (e : P.DK ≃ Bits b) (ks : Block n b) (m : Private P n)
    (t : Addresses n → P.Coins) (s : Seed P D N)
    (write : Packet P D N → Tail n b) : Cipher P n b :=
  (fun i => P.enc (e.symm (getHead ks.1 i)) (m i) (t i),
    shift ks.2 (write (row s (m none))))

def scalar (e : P.DK ≃ Bits b) (a : Private P n) (f : Public P n)
    (c : Cipher P n b) (z : Tail n b → Bits b → ℝ) (u : Block n b) : ℝ :=
  z (shift (pack (table e f a)).2 c.2) u.1.1

theorem transfer (K : Keys P) (e : P.DK ≃ Bits b) (a f p q : Public P n)
    (t : Addresses n → P.Coins) (s : Seed P D N) (write : Packet P D N → Tail n b)
    (z : Tail n b → Bits b → ℝ) :
    let c := enclose e (pack (table e a (K.sk ∘ f))) (K.sk ∘ p) t s write
    let read := scalar e (K.sk ∘ a) f c z
    let original := z (write (row s (K.sk (p none))))
    read (pack (table e q (K.sk ∘ p))) - (𝔼 u, read u) =
      original (e (P.share (q none) (K.sk (p none)))) - 𝔼 y, original y := by
  dsimp only [scalar, enclose, Function.comp_apply]
  rw [symmetric K e a f]
  simp only [twice]
  exact congrArg (_ - ·) (head_first (z (write (row s (K.sk (p none))))) n)

structure Player (P : Suite) (D N b : ℕ) (State : Type) where
  plan : P.PK → (Fin N → P.PK × P.SK) → State × (Fin N → Fin D)
  run : State → (Fin D → P.PK) → P.PK → (Fin N → P.CT) → Bits b → ℝ

variable {State : Type}

def project (a : Player P D N b State) (q p : P.PK) (r : Packet P D N) : Bits b → ℝ :=
  let u := a.plan q r.old
  a.run u.1 r.focus p (fun i => r.cells (u.2 i) i)

theorem same_gap (K : Keys P) (e : P.DK ≃ Bits b) (a f p q : Public P n)
    (t : Addresses n → P.Coins) (s : Seed P D N)
    (write : Packet P D N → Tail n b) (parse : Tail n b → Packet P D N)
    (ok : parse (write (row s (K.sk (p none)))) = row s (K.sk (p none)))
    (z : Player P D N b State) :
    let c := enclose e (pack (table e a (K.sk ∘ f))) (K.sk ∘ p) t s write
    let read := scalar e (K.sk ∘ a) f c
      (fun word => project z (q none) (p none) (parse word))
    let original := project z (q none) (p none) (row s (K.sk (p none)))
    read (pack (table e q (K.sk ∘ p))) - (𝔼 u, read u) =
      original (e (P.share (q none) (K.sk (p none)))) - 𝔼 y, original y := by
  have h := transfer K e a f p q t s write
    (fun word => project z (q none) (p none) (parse word))
  dsimp only at h ⊢
  rw [ok] at h
  exact h

theorem width_zero (read : Bits 0 → ℝ) (key : Bits 0) :
    read key - (𝔼 u, read u) = 0 := by
  have h : read = fun _ => read key := funext fun _ => congrArg read (Subsingleton.elim _ _)
  exact sub_eq_zero.mpr (by
    conv => rhs; rw [h, Fintype.expect_const])

end Proofs.BeeKEM.Security.ScalarTransfer

end
