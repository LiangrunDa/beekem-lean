import Scratch.BeeKEMPPT.Research.matrix.PublicReader

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

def reduced (S : Setup P bits) (W : Wire P) (z : ℕ) (i : Fin (2^(S.pairs z).length))
    (f : Word → Bool) : ℝ :=
  ConditionalHKR.gap S W (fun x ↦ f x.1.2) z i []

abbrev Token (M : ℕ) := Bits (Indexed.digits M)

def picked (M : ℕ) (a b : Token M) : ℕ × ℕ :=
  (Indexed.window M (List.ofFn a),Indexed.slot M (List.ofFn b))

def average (M R : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  𝔼 a : Token M, 𝔼 b : Token M, 𝔼 c : Token R, 𝔼 d : Token R,
    f (picked M a b).1 (picked M a b).2 ((picked R c d).1 - 1) (picked R c d).2 ^ 2

theorem average_eq (M R : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (𝔼 t : Bits (block M + block R),
      let a := pick M ((List.ofFn t).take (block M))
      let b := pick R ((List.ofFn t).drop (block M))
      f a.1 a.2 (b.1 - 1) b.2 ^ 2) = average M R f := by
  refine (Indexed.two (block M) (block R) (fun a b ↦
    f (pick M a).1 (pick M a).2 ((pick R b).1 - 1) (pick R b).2 ^ 2)).trans ?_
  let inner := fun x y ↦ 𝔼 t : Bits (block R), f (Indexed.window M x) (Indexed.slot M y)
    ((pick R (List.ofFn t)).1 - 1) (pick R (List.ofFn t)).2 ^ 2
  refine (Indexed.two (Indexed.digits M) (Indexed.digits M) inner).trans ?_
  refine expect_congr rfl fun a _ ↦ expect_congr rfl fun b _ ↦ ?_
  exact Indexed.two (Indexed.digits R) (Indexed.digits R) (fun x y ↦
    f (picked M a b).1 (picked M a b).2 (Indexed.window R x - 1) (Indexed.slot R y) ^ 2)

theorem dominate (M R : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) {k i j v : ℕ}
    (hk : 1 ≤ k) (up : k ≤ M + 2) (hi : i ≤ M) (hj : j ≤ R) (hv : v ≤ R) :
    f k i j v ^ 2 ≤ (Indexed.count M : ℝ) * ((Indexed.count R : ℝ) * average M R f) := by
  refine (Indexed.entry M (fun a b ↦ f a b j v) hk up hi).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold average
  rw [mul_expect]
  refine expect_le_expect fun a _ ↦ ?_
  rw [mul_expect]
  refine expect_le_expect fun b _ ↦ ?_
  exact Indexed.entry R (fun c d ↦ f (picked M a b).1 (picked M a b).2 (c-1) d)
    (k := j+1) (Nat.succ_pos _) (by omega) hv

variable (g : Run P bits σ) (C : Local) (y b : Bool)

def pointGap (a : g.PairSeed) (p : g.Fixed) (t : g.Sample) (u : Extra g)
    (k i j v : ℕ) :=
  reduced g.S g.W g.z (rank _ a) (fun w ↦
    score g.S C g.D g.N g.A y b g.z k i j v w (fixedWrite p) (List.ofFn t) (List.ofFn u))

abbrev totalEnergy :=
  ConditionalHKR.energy g.S g.W (width g.S g.D g.N g.q g.L)
    (read g.S C g.D g.N g.q g.L g.A y b) g.z

theorem expand :
    totalEnergy g C y b =
      𝔼 a, 𝔼 p, 𝔼 t, 𝔼 u,
        average (g.q g.z) (g.D g.z + g.N g.z) (pointGap g C y b a p t u) := by
  let n := g.q g.z
  let R := g.D g.z + g.N g.z
  let l := (g.S.pairs g.z).length
  let h := fixedLength l (g.L g.z) (bits g.z)
  let s := tapeLength g.S g.D g.N g.z
  let r := g.slots * bits g.z
  unfold totalEnergy ConditionalHKR.energy
  rw [retry]
  refine expect_congr rfl fun a _ ↦ ?_
  rw [retry]
  let run := fun (d : FixedWords) (t u : Word) (k i j v : ℕ) ↦
    reduced g.S g.W g.z (rank _ a) (fun w ↦ score g.S C g.D g.N g.A y b g.z k i j v w d t u)
  let F := fun (d : FixedWords) (t u w : Word) ↦
    let i := pick n (w.take (block n))
    let j := pick R (w.drop (block n))
    run d t u i.1 i.2 (j.1 - 1) j.2 ^ 2
  let G := fun d : Word × Word × Word × Word ↦ F (fixedRead l (g.L g.z) d.1)
    d.2.1 d.2.2.1 d.2.2.2
  refine Eq.trans ?_ ((Indexed.four h s r (block n + block R) G).trans ?_)
  · refine expect_congr rfl fun x _ ↦ ?_
    simp only [ConditionalHKR.tape,Equiv.symm_apply_apply]
    rfl
  let H := fun d ↦ 𝔼 t : g.Sample, 𝔼 u : Extra g, 𝔼 w : Bits (block n + block R),
    F d (List.ofFn t) (List.ofFn u) (List.ofFn w)
  refine (fixed_law l (g.L g.z) (bits g.z) H).trans ?_
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun t _ ↦ expect_congr rfl fun u _ ↦ ?_
  exact average_eq n R (pointGap g C y b a p t u)

theorem point_bound (hk : 1 ≤ g.k) (up : g.k ≤ g.q g.z+2)
    (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    (𝔼 a, 𝔼 p, 𝔼 t, 𝔼 u, (pointGap g C y b a p t u g.k i.val j.val v.val)^2) ≤
      (Indexed.count (g.q g.z) : ℝ) * ((Indexed.count (g.D g.z + g.N g.z) : ℝ) *
        totalEnergy g C y b) := by
  rw [expand]
  simp only [mul_expect]
  refine expect_le_expect fun a _ ↦ expect_le_expect fun p _ ↦ expect_le_expect fun t _ ↦
    expect_le_expect fun u _ ↦ ?_
  simpa only [mul_expect] using
    dominate (g.q g.z) (g.D g.z + g.N g.z) (pointGap g C y b a p t u)
      hk up (show i.val ≤ g.q g.z from Nat.le_of_lt_succ i.isLt) (j := j.val) (v := v.val)
      (by omega) (by omega)

#print axioms point_bound

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
