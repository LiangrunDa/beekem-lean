import Scratch.BeeKEMPPT.Research.global.IndexReference
import Scratch.BeeKEMPPT.Research.matrix.KeyTime

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators

def segments (a b c : ℕ) (w : Word) : Word × Word × Word × Word :=
  (w.take a,(w.drop a).take b,((w.drop a).drop b).take c,((w.drop a).drop b).drop c)

theorem segments_time {X : Type} {e : X ↪ Word} {a b c : X → ℕ} {w : X → Word}
    (ha : ComputableInPolyTime a e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hc : ComputableInPolyTime c e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => segments (a x) (b x) (c x) (w x)) e
      (encProd encBits (encProd encBits (encProd encBits encBits))) := by
  have s := Machine.skip_time hw ha
  have t := Machine.skip_time s hb
  exact (take_time hw ha).prod ((take_time s hb).prod ((take_time t hc).prod (Machine.skip_time t hc)))

theorem two (a b : ℕ) (g : Word → Word → ℝ) :
    (𝔼 t : Bits (a+b), g ((List.ofFn t).take a) ((List.ofFn t).drop a)) =
    𝔼 x : Bits a, 𝔼 y : Bits b, g (List.ofFn x) (List.ofFn y) := by
  let h := fun p : Bits a × Bits b => g (List.ofFn p.1) (List.ofFn p.2)
  refine Eq.trans ?_ (uniform_product h)
  refine Fintype.expect_equiv (cut a b) _ _ (fun t => ?_)
  rw [KeyLaw.split_left,KeyLaw.split_right]

theorem four (a b c d : ℕ) (g : Word × Word × Word × Word → ℝ) :
    (𝔼 t : Bits (a+(b+(c+d))), g (segments a b c (List.ofFn t))) =
    𝔼 x : Bits a, 𝔼 y : Bits b, 𝔼 u : Bits c, 𝔼 v : Bits d,
      g (List.ofFn x,List.ofFn y,List.ofFn u,List.ofFn v) := by
  refine (two a (b+(c+d)) (fun x w =>
    g (x,w.take b,(w.drop b).take c,(w.drop b).drop c))).trans ?_
  refine expect_congr rfl fun x _ => ?_
  refine (two b (c+d) (fun y w => g (List.ofFn x,y,w.take c,w.drop c))).trans ?_
  refine expect_congr rfl fun y _ => ?_
  exact two c d (fun u v => g (List.ofFn x,List.ofFn y,u,v))

variable {P : ℕ → Suite} {bits m q r D N : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type}

def refSize (S : Setup P bits) (D N : ℕ → ℕ) (z : ℕ) :=
  (S.pairs z).length + ((S.pairs z).length + (tapeLength S D N z + bits z))

def refTape (S : Setup P bits) (D N : ℕ → ℕ) (z : ℕ) (w : Word) :=
  segments (S.pairs z).length (S.pairs z).length (tapeLength S D N z) w

theorem refTape_law (p : Inputs S W m q r) (D N : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) (ω : Word) :
    (𝔼 t : Bits (refSize S D N z),
        diff (reference S p.program D N A z ω (refTape S D N z (List.ofFn t)))) =
      Projection.gap S W D N A z ω hd :=
  (four (S.pairs z).length (S.pairs z).length (tapeLength S D N z) (bits z)
    (fun v => diff (reference S p.program D N A z ω v))).trans (reference_law p D N A z hd ω)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed
