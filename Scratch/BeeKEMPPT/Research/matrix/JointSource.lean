import Scratch.BeeKEMPPT.Research.matrix.JointBatch

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
open IdealSecret PPT PPT.Frontier Finset Record
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Rectangle (order sign)
open scoped BigOperators
set_option synthInstance.maxSize 2048

abbrev PublicTape (n d b l : ℕ) :=
  Bits d × Bits l × (Fin n → Bits l × Bits b × Bits b) × (Fin n → Bool)
abbrev Training (b l c : ℕ) := Bits l × Bits l × Bits l × Bits b × Bits c
abbrev Old (P : Suite) := P.PK × P.SK
abbrev Mail (P : Suite) := P.PK × P.CT

variable {P : Suite} {n d b l c : ℕ} (e : P.DK ≃ Bits b)
    (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)

def fair (x : PublicTape n d b l) : Common P n d :=
  let col := x.2.2.1
  ⟨x.1,(pair x.2.1).1,fun i ↦ (pair (col i).1).1,
    fun i ↦ (e.symm (col i).2.1,e.symm (col i).2.2),x.2.2.2⟩

def localOld (w : Training b l c) : Old P := pair w.1

def localMail (w : Training b l c) : Mail P :=
  let pad := (pair w.2.2.1).2
  ((pair w.2.1).1,P.enc (e.symm w.2.2.2.1) pad (coin w.2.2.2.2))

variable {A H : Type}

structure Support (P : Suite) (n d : ℕ) (A H : Type) where
  cost : H → A → ℝ
  K : Common P n d → Old P → Set (ℝ × A)
  L : Common P n d → Mail P → Set (ℝ × A)
  f : Common P n d → Old P → H → ℝ
  g : Common P n d → Mail P → H → ℝ
  left : ∀ y u h a x, (a,x) ∈ K y u → a - cost h x ≤ f y u h
  right : ∀ y v h a x, (a,x) ∈ L y v → a + cost h x ≤ g y v h

namespace Support
variable (G : Support P n d A H)

def sides : Sides (Common P n d) (Old P) (Mail P) (Training b l c) H where
  left := localOld pair
  right := localMail e pair coin
  f := G.f
  g := G.g

def Allows (data : Data P n d) (q : ℝ) :=
  ∃ a b x, (a,x) ∈ G.K data.1 data.2.1 ∧ (b,x) ∈ G.L data.1 data.2.2 ∧ q ≤ a+b

theorem upper (data : Data P n d) {q : ℝ} (yes : G.Allows data q) (h : H) :
    q ≤ G.f data.1 data.2.1 h + G.g data.1 data.2.2 h :=
  shared_bound G.cost _ _ (G.left _ _) (G.right _ _) yes h

def CrossWitness : Prop :=
  ∀ y : PublicTape n d b l, ∀ w w' : Training b l c,
    G.Allows (fair e pair y,localOld pair w,localMail e pair coin w') (-1)

theorem pairs (ok : G.CrossWitness e pair coin) : (G.sides e pair coin).AllPairs (fair e pair) := by
  intro y w w' h
  exact G.upper _ (ok y w w') h

end Support

theorem signed_cap (n : ℕ) (obs : Bits d → Observe P)
    (ok : ∀ ω a f m q C y, obs ω a f m q C y ∈ Set.Icc 0 1)
    (data : Data P n d) (i : Fin n) : signed obs data i ∈ Set.Icc (-1) 1 := by
  have low := ok data.1.tape data.2.1 data.2.2.1 data.1.root (data.1.tag i) data.2.2.2 (data.1.cand i).1
  have high := ok data.1.tape data.2.1 data.2.2.1 data.1.root (data.1.tag i) data.2.2.2 (data.1.cand i).2
  simp only [Set.mem_Icc] at low high
  unfold signed
  dsimp only
  cases data.1.dir i <;> simp only [sign, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
    constructor <;> linarith

theorem score_cap (n : ℕ) [NeZero n] (obs : Bits d → Observe P)
    (ok : ∀ ω a f m q C y, obs ω a f m q C y ∈ Set.Icc 0 1)
    (data : Data P n d) (s : Bool) : sign s * score obs data ≤ 1 := by
  rw [score, mul_expect]
  refine expect_le univ_nonempty fun i _ ↦ ?_
  have side := signed_cap n obs ok data i
  rw [Set.mem_Icc] at side
  cases s <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> linarith

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Joint.Batch
