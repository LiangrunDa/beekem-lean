import Scratch.BeeKEMPPT.Research.global.ScalarProduct

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record

open IdealSecret Finset
open scoped BigOperators

variable {I X Y : Type} {c : ℕ}

def move (t : X → Bits c) : Equiv.Perm (X → Bits c) where
  toFun v x := add (t x) (v x)
  invFun v x := add (t x) (v x)
  left_inv v := by funext x; exact add_add (t x) _
  right_inv v := by funext x; exact add_add (t x) _

theorem slide [Fintype X] [DecidableEq X] (f : I → X) (d : I → Bits c)
    (h : Function.FactorsThrough d f) (score : (I → Bits c) → ℝ) :
    (𝔼 v : (X → Bits c), score (fun i => add (d i) (v (f i)))) =
      𝔼 v : (X → Bits c), score (v ∘ f) := by
  let t := Function.extend f d (fun _ _ => false)
  refine Fintype.expect_equiv (move t) _ _ fun v => congrArg score ?_
  funext i
  exact congrArg (fun x => add x (v (f i))) (h.extend_apply (fun _ _ => false) i).symm

theorem reindex [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : I → X) (g : I → Y) (h : ∀ i j, f i = f j ↔ g i = g j)
    (score : (I → Bits c) → ℝ) :
    (𝔼 v : (X → Bits c), score (v ∘ f)) = 𝔼 w : (Y → Bits c), score (w ∘ g) := by
  calc
    _ = 𝔼 w : (Y → Bits c), 𝔼 v : (X → Bits c),
        score (fun i => add (w (g i)) (v (f i))) := by
      rw [← Fintype.expect_const (ι := Y → Bits c) (𝔼 v : (X → Bits c), score (v ∘ f))]
      refine expect_congr rfl fun w _ => Eq.symm ?_
      exact slide f (w ∘ g) (fun i j e => congrArg w ((h i j).mp e)) score
    _ = 𝔼 v : (X → Bits c), 𝔼 w : (Y → Bits c),
        score (fun i => add (w (g i)) (v (f i))) := expect_comm _ _ _
    _ = _ := by
      rw [← Fintype.expect_const (ι := X → Bits c) (𝔼 w : (Y → Bits c), score (w ∘ g))]
      refine expect_congr rfl fun v _ => ?_
      rw [← slide g (v ∘ f) (fun i j e => congrArg v ((h i j).mpr e)) score]
      refine expect_congr rfl fun w _ => congrArg score ?_
      funext i
      exact add_comm _ _

variable {D N : ℕ} {K : Type} [DecidableEq K]

def first (a : Fin N → K) (i : Fin N) : Fin N :=
  let s := univ.filter fun j => a j = a i
  s.min' ⟨i, by simp [s]⟩

theorem at_first (a : Fin N → K) (i : Fin N) :
    a (first a i) = a i :=
  (mem_filter.mp (min'_mem (univ.filter fun j => a j = a i) ⟨i, by simp⟩)).2

theorem first_iff (a : Fin N → K) (i j : Fin N) :
    first a i = first a j ↔ a i = a j := by
  constructor
  · intro h
    exact (at_first a i).symm.trans ((congrArg a h).trans (at_first a j))
  · intro h
    unfold first
    simp only [h]

theorem first_le (a : Fin N → K) {i j : Fin N} (h : a j = a i) :
    first a i ≤ j :=
  min'_le _ _ (by simp [h])

def wide (a : Fin N → K) (v : Fin N → Fin D) (i : Fin N) :=
  (v i, first a i)

def thin (a : Fin N → K) (v : Fin N → Fin D) :=
  first (fun i => (v i, a i))

theorem same_addresses (a : Fin N → K) (v : Fin N → Fin D) (i j : Fin N) :
    wide a v i = wide a v j ↔ thin a v i = thin a v j := by
  simp only [wide, thin, first_iff, Prod.mk.injEq]

theorem selected_law (a : Fin N → K) (v : Fin N → Fin D) (score : (Fin N → Bits c) → ℝ) :
    (𝔼 t : (Fin D × Fin N → Bits c), score (t ∘ wide a v)) =
      𝔼 u : (Fin N → Bits c), score (u ∘ thin a v) :=
  reindex _ _ (same_addresses a v) score

variable {P : Suite} {b n l : ℕ} {State : Type}
abbrev Pairs (P : Suite) (u : ℕ) := Fin u → P.PK × P.SK
abbrev Coins (D N c : ℕ) := Fin D × Fin N → Bits c

def pick (a : Fin N → K) (t : Coins D N c) (j : Fin D) (p : K) : Bits c :=
  let s := univ.filter fun i => a i = p
  if h : s.Nonempty then t (j, s.min' h) else fun _ => false

theorem pick_old (a : Fin N → K) (t : Coins D N c) (j : Fin D) (i : Fin N) :
    pick a t j (a i) = t (j, first a i) := by
  unfold pick
  exact dite_eq_left ⟨i, by simp⟩

def pubs (r : Pairs P N) (i : Fin N) : P.PK := (r i).1

def make (coin : Bits c → P.Coins) (r : Pairs P N) (f : Pairs P D)
    (t : Coins D N c) : Seed P D N :=
  ⟨r, f, fun j p => coin (pick (pubs r) t j p)⟩

def deliver (coin : Bits c → P.Coins) (r : Pairs P N) (f : Pairs P D) (m : P.SK)
    (v : Fin N → Fin D) (t : Fin N → Bits c) (i : Fin N) : P.CT :=
  let j := v i
  let msg := if h : j.val + 1 < D then (f ⟨j.val+1,h⟩).2 else m
  P.enc (P.share (pubs r i) (f j).2) msg (coin (t i))

theorem deliver_wide (coin : Bits c → P.Coins) (r : Pairs P N) (f : Pairs P D)
    (t : Coins D N c) (m : P.SK) (v : Fin N → Fin D) :
    (fun i => (row (make coin r f t) m).cells (v i) i) =
      deliver coin r f m v (t ∘ wide (pubs r) v) := by
  funext i
  simp only [row, make, deliver]
  rw [show (r i).1 = pubs r i from rfl, pick_old]
  rfl

def chosen (coin : Bits c → P.Coins) (z : Player P D N b State) (q p : P.PK)
    (r : Pairs P N) (f : Pairs P D) (m : P.SK) (u : Fin N → Bits c) : Bits b → ℝ :=
  let h := z.plan q r
  z.run h.1 (pubs f) p (deliver coin r f m h.2 (u ∘ thin (pubs r) h.2))

theorem project_law (coin : Bits c → P.Coins) (z : Player P D N b State) (q p : P.PK)
    (r : Pairs P N) (f : Pairs P D) (m : P.SK) (score : (Bits b → ℝ) → ℝ) :
    (𝔼 t : Coins D N c, score (project z q p (row (make coin r f t) m))) =
      𝔼 u, score (chosen coin z q p r f m u) := by
  let h := z.plan q r
  let g := fun w => score (z.run h.1 (pubs f) p (deliver coin r f m h.2 w))
  refine Eq.trans ?_ (selected_law (pubs r) h.2 g)
  refine expect_congr rfl fun t _ => congrArg score ?_
  exact congrArg (z.run h.1 (pubs f) p) (deliver_wide coin r f t m h.2)

abbrev length (D N l c : ℕ) := N*l + (D*l + (D*N)*c)

abbrev Samples (D N l c : ℕ) := Tail N l × Tail D l × Coins D N c

def flatten (D N c : ℕ) : Bits (D*N*c) ≃ Coins D N c :=
  (Product.vector (D*N) c).trans
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Bits c)))

def unpack (D N l c : ℕ) : Bits (length D N l c) ≃ Samples D N l c :=
  (Product.cut (N*l) (D*l+D*N*c)).trans
    ((Product.vector N l).prodCongr
      ((Product.cut (D*l) (D*N*c)).trans ((Product.vector D l).prodCongr (flatten D N c))))

def seed (D N : ℕ) (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (t : Bits (length D N l c)) : Seed P D N :=
  let u := unpack D N l c t
  make coin (pair ∘ u.1) (pair ∘ u.2.1) u.2.2

def payload (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (write : Packet P D N → Tail n b) : Product.Payload P n b where
  D := D
  N := N
  length := length D N l c
  seed := seed D N pair coin
  write := write

theorem seed_law (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (z : Player P D N b State) (q p : P.PK) (m : P.SK) (score : (Bits b → ℝ) → ℝ) :
    (𝔼 t, score (project z q p (row (seed D N pair coin t) m))) =
      𝔼 x : Tail N l, 𝔼 y : Tail D l, 𝔼 u,
        score (chosen coin z q p (pair ∘ x) (pair ∘ y) m u) := by
  let g := fun w : Samples D N l c =>
    score (project z q p (row (make coin (pair ∘ w.1) (pair ∘ w.2.1) w.2.2) m))
  refine (Fintype.expect_equiv (unpack D N l c) _ g (fun _ => rfl)).trans ?_
  refine (uniform_product g).trans ?_
  refine expect_congr rfl fun x _ => ?_
  refine (uniform_product (fun w => g (x, w))).trans ?_
  refine expect_congr rfl fun y _ => ?_
  exact project_law coin z q p (pair ∘ x) (pair ∘ y) m score

end Proofs.BeeKEM.Security.ScalarTransfer.Record
