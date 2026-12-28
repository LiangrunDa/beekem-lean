import Scratch.BeeKEMPPT.Research.matrix.ScalarRectangle

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle.Grid
open IdealSecret PPT PPT.Frontier Finset Record
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators
set_option synthInstance.maxSize 2048

section
variable {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']

def UniformAt (f : X → Y) := ∀ g : Y → ℝ, (𝔼 x, g (f x)) = 𝔼 y, g y

theorem UniformAt.prod {f : X → Y} {f' : X' → Y'} (h : UniformAt f) (h' : UniformAt f') :
    UniformAt (Prod.map f f') := by
  intro g
  rw [uniform_product, uniform_product g]
  refine Eq.trans ?_ (h (fun z ↦ 𝔼 y, g (z,y)))
  refine expect_congr rfl fun x _ ↦ ?_
  exact h' (fun y ↦ g (f x,y))

theorem atIndex (X : Type) [Fintype X] [Nonempty X] [DecidableEq Y] (i : Y) :
    UniformAt (fun f : Y → X ↦ f i) := by
  intro g
  refine (Fintype.expect_equiv (Equiv.funSplitAt i X) _ (fun x ↦ g x.1) (fun _ ↦ rfl)).trans ?_
  rw [uniform_product]
  simp only [Fintype.expect_const]

end

abbrev Edge (n m : ℕ) := Fin n × Fin m × Fin n
abbrev Root (m : ℕ) := Fin m × Fin m
abbrev Endpoints (n m l : ℕ) :=
  (Fin n × Fin m → Bits l) × (Fin n → Bits l) × (Fin m → Bits l) × (Fin m → Bits l)
abbrev Noise (n m b c : ℕ) :=
  (Edge n m → Bits c) × (Edge n m → Bits b) × (Edge n m → Bits c) × (Root m → Bits b)
abbrev Signs (n m : ℕ) := (Edge n m → Bool) × (Root m → Bool)
abbrev Tape (n m b l c : ℕ) := Endpoints n m l × Noise n m b c × Signs n m
abbrev Point (b l c : ℕ) :=
  (Bits l × Bits l × Bits l × Bits l) × (Bits c × Bits b × Bits c × Bits b) × Bool × Bool

variable {b l c n m : ℕ}

def draw (i k : Fin n) (j a : Fin m) : Tape n m b l c → Point b l c :=
  Prod.map ((Prod.map (fun v ↦ v (i,j))
    (Prod.map (fun v ↦ v k) (Prod.map (fun v ↦ v j) (fun v ↦ v a)))))
    (Prod.map (Prod.map (fun v ↦ v (i,j,k))
      (Prod.map (fun v ↦ v (i,j,k)) (Prod.map (fun v ↦ v (i,j,k)) (fun v ↦ v (j,a)))))
      (Prod.map (fun v ↦ v (i,j,k)) (fun v ↦ v (j,a))))

theorem draw_law (i k : Fin n) (j a : Fin m) :
    UniformAt (draw (b := b) (l := l) (c := c) i k j a) := by
  unfold draw
  repeat' first | apply UniformAt.prod | apply atIndex

variable {P : Suite} (e : P.DK ≃ Bits b)
    (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins) (obs : Observe P)

def S (s : Signs n m) (i k : Fin n) (j : Fin m) := sign (s.1 (i,j,k))
def T (s : Signs n m) (j a : Fin m) := sign (s.2 (j,a))

def H (u : Tape n m b l c) (i k : Fin n) (j a : Fin m) : ℝ :=
  let old := pair (u.1.1 (i,j))
  let focus := pair (u.1.2.1 k)
  let msg := pair (u.1.2.2.1 j)
  let tag := pair (u.1.2.2.2 a)
  let noise := u.2.1
  let edge : Edge n m := (i,j,k)
  let box := P.enc (P.share old.1 focus.2) msg.2 (coin (noise.1 edge))
  let box' := P.enc (e.symm (noise.2.1 edge)) msg.2 (coin (noise.2.2.1 edge))
  let cand := P.share tag.1 msg.2
  let cand' := e.symm (noise.2.2.2 (j,a))
  mixed (obs old focus.1 msg.1 tag.1)
    (order (u.2.2.1 edge) box box') (order (u.2.2.2 (j,a)) cand cand')

def atPoint (x : Point b l c) : ℝ :=
  sample e coin obs (pair x.1.1) (pair x.1.2.1) (pair x.1.2.2.1) (pair x.1.2.2.2)
    x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 x.2.2.1 x.2.2.2

theorem atEntry (i k : Fin n) (j a : Fin m) :
    (𝔼 u : Tape n m b l c, S u.2.2 i k j * T u.2.2 j a * H e pair coin obs u i k j a) =
      tensor e pair coin obs := by
  refine (draw_law i k j a (atPoint e pair coin obs)).trans ?_
  simp only [Point, uniform_product, atPoint, tensor, cell]

abbrev Axes (n m : ℕ) := (Fin n × Fin n) × (Fin m × Fin m)

def average (n m : ℕ) : ℝ :=
  𝔼 u : Tape n m b l c, 𝔼 x : Axes n m,
    S u.2.2 x.1.1 x.1.2 x.2.1 * T u.2.2 x.2.1 x.2.2 *
      H e pair coin obs u x.1.1 x.1.2 x.2.1 x.2.2

theorem average_eq (hn : 0 < n) (hm : 0 < m) :
    average e pair coin obs n m = tensor e pair coin obs := by
  have : Nonempty (Axes n m) := ⟨((⟨0,hn⟩,⟨0,hn⟩),⟨0,hm⟩,⟨0,hm⟩)⟩
  rw [average, expect_comm]
  simp only [atEntry, Fintype.expect_const]

section
variable {R : ℕ → Suite} {bits : ℕ → ℕ}
    (D : Setup R bits) (W : Wire R) (Z : Test → Bool) (r : ℕ → ℕ) (z : ℕ)

def joint (n m : ℕ) : ℝ :=
  𝔼 ω : Bits (r z), average (D.key z) (fun t ↦ ((D.pairs z).run t).value)
    (fun t ↦ ((D.coins z).run t).value) (observe D W Z z (List.ofFn ω)) n m

theorem joint_eq (hn : 0 < n) (hm : 0 < m) :
    joint D W Z r z n m = correlation D W Z r z := by
  unfold joint correlation
  refine expect_congr rfl fun _ _ ↦ average_eq _ _ _ _ hn hm

theorem exact_gap (hn : 0 < n) (hm : 0 < m) :
    mean D W Z r z = replaced D W Z r z + 2 * joint D W Z r z n m := by
  rw [joint_eq _ _ _ _ _ hn hm, mean_law, add_sub_cancel]

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Rectangle.Grid
