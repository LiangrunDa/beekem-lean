import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairSupport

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

abbrev FixedWords := Word × Word × Word × Word × Word

abbrev fixedCode := encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))

abbrev fixedLength (l L b : ℕ) := l+(L+(l+(l+b)))

def fixedRead (l L : ℕ) (w : Word) : FixedWords :=
  let t := Indexed.segments l L l w
  (t.1,t.2.1,t.2.2.1,t.2.2.2.take l,t.2.2.2.drop l)

def fixedWrite {l L b : ℕ} (p : Bits l × Bits L × Bits l × Bits l × Bits b) : FixedWords :=
  (List.ofFn p.1,List.ofFn p.2.1,List.ofFn p.2.2.1,List.ofFn p.2.2.2.1,List.ofFn p.2.2.2.2)

theorem fixedRead_time {X : Type} {e : X ↪ Word} {l t : X → ℕ} {w : X → Word}
    (hl : ComputableInPolyTime l e encUnary) (hL : ComputableInPolyTime t e encUnary)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ fixedRead (l x) (t x) (w x)) e fixedCode := by
  have u := Indexed.segments_time hl hL hl hw
  have v := u.snd'.snd'.snd'
  exact u.fst'.prod (u.snd'.fst'.prod (u.snd'.snd'.fst'.prod
    ((take_time v hl).prod (Product.Machine.skip_time v hl))))

theorem fixed_law (l L b : ℕ) (F : FixedWords → ℝ) :
    (𝔼 t : Bits (fixedLength l L b), F (fixedRead l L (List.ofFn t))) =
      𝔼 p : Bits l × Bits L × Bits l × Bits l × Bits b, F (fixedWrite p) := by
  refine (Indexed.four l L l (l+b)
    (fun t ↦ F (t.1,t.2.1,t.2.2.1,t.2.2.2.take l,t.2.2.2.drop l))).trans ?_
  simp only [uniform_product]
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun w _ ↦ expect_congr rfl fun y _ ↦ ?_
  exact Indexed.two l b (fun a u ↦ F (List.ofFn x,List.ofFn w,List.ofFn y,a,u))

def keyRead (N b j i : ℕ) (u : Word) := part b (i+N*j) u

theorem keyRead_time {X : Type} {e : X ↪ Word} {n b j i : X → ℕ} {u : X → Word}
    (hN : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ keyRead (n x) (b x) (j x) (i x) (u x)) e encBits :=
  part_time hb (unary_add' hi (unary_mul' hN hj)) hu

def uniform (D N b : ℕ) : Bits (D*N*b) ≃ (Fin D → Fin N → Bits b) :=
  (Record.flatten D N b).trans (Equiv.curry (Fin D) (Fin N) (Bits b))

theorem keyRead_uniform (D N b : ℕ) (j : Fin D) (i : Fin N) (u : Bits (D*N*b)) :
    keyRead N b j.val i.val (List.ofFn u) = List.ofFn (uniform D N b u j i) :=
  Record.Machine.vector_part _ (finProdFinEquiv (j,i))

#print axioms fixed_law
#print axioms keyRead_uniform

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
