module

public import Proofs.BeeKEM.PPT.Scalar.Calibration

@[expose] public section
noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.MessageTable

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word}
    (p : Inputs S W m q r)

def eval (D N : ℕ → ℕ) (A : Projection.Stages σ) (z : ℕ)
    (ω f pad w pk label tape u : Word) : Bool :=
  let msg := (p.program.share (z,f,w)).zipWith Bool.xor pad
  let record := Record.Machine.run S p.program D N (z,msg,tape)
  Projection.score A z (D z) (N z) ω (label, pk, record, u)

theorem eval_time {Y : Type} {e : Y ↪ Word} {z : Y → ℕ}
    {A : Projection.Stages σ} {ω f pad w pk label tape u : Y → Word}
    (ht : Projection.Time s A)
    (hd : ComputableInPolyTime D encUnary encUnary)
    (hn : ComputableInPolyTime N encUnary encUnary)
    (hz : ComputableInPolyTime z e encUnary)
    (hω : ComputableInPolyTime ω e encBits)
    (hf : ComputableInPolyTime f e encBits)
    (hp : ComputableInPolyTime pad e encBits)
    (hw : ComputableInPolyTime w e encBits)
    (hx : ComputableInPolyTime pk e encBits)
    (hy : ComputableInPolyTime label e encBits)
    (ha : ComputableInPolyTime tape e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun j => eval p D N A (z j) (ω j) (f j) (pad j) (w j)
      (pk j) (label j) (tape j) (u j)) e encBool := by
  have key := p.good.time.share.comp (hz.prod (hf.prod hw))
  have msg := bitsZipWithInput Bool.xor key hp
  have recTime := (Record.Machine.time p hd hn).comp (hz.prod (msg.prod ha))
  exact Projection.score_time ht hz (hd.comp hz) (hn.comp hz) hω hy hx recTime hu

def draw (D N : ℕ → ℕ) (A : Projection.Stages σ) (z : ℕ)
    (a f : Bits (S.pairs z).length) (w ω : Word)
    (v : Word × Word × Word × Word) : Bool × Bool :=
  let old := p.program.pair (z,List.ofFn a)
  let focus := p.program.pair (z,List.ofFn f)
  let root := p.program.pair (z,v.1)
  let label := (p.program.pair (z,v.2.1)).1
  let d := (p.program.share (z,old.1,focus.2)).zipWith Bool.xor root.2
  let out := eval p D N A z ω focus.1 d w root.1 label v.2.2.1
  (out (p.program.share (z,label,root.2)),out v.2.2.2)

theorem exchange (z : ℕ) (a f : Bits (S.pairs z).length) :
    (P z).share ((S.pairs z).run f).value.1 ((S.pairs z).run a).value.2 =
      (P z).share ((S.pairs z).run a).value.1 ((S.pairs z).run f).value.2 := by
  rw [← S.pointwise z a, ← S.pointwise z f, (S.K z).symmetry]

theorem sample (D N : ℕ → ℕ) (A : Projection.Stages σ) (z : ℕ)
    (a f x : Bits (S.pairs z).length) (ω y t u : Word) :
    draw p D N A z a f (message S z ((S.pairs z).run a).value.2)
      ω (List.ofFn x,y,t,u) =
      Indexed.reference S p.program D N A z ω (List.ofFn x,y,t,u) := by
  have h (k : Bits (bits z)) (s : (P z).SK) :
      (List.ofFn k).zipWith Bool.xor ((List.ofFn k).zipWith Bool.xor (message S z s)) =
        message S z s := by
    unfold message
    rw [KeyLaw.xor_word, KeyLaw.xor_word, add_add]
  simp only [draw, eval, Indexed.reference, p.good.keys z a, p.good.keys z f,
    p.good.keys z x]
  rw [p.good.share, p.good.share, exchange (S := S) z a f, h]

theorem mean (D N L : ℕ → ℕ) (A : Projection.Stages σ) (z : ℕ)
    (a f : Bits (S.pairs z).length) (hd : 0 < N z → 0 < D z) :
    (𝔼 ω : Bits (L z), 𝔼 x : Bits (S.pairs z).length, 𝔼 y : Bits (S.pairs z).length,
      𝔼 t : Bits (tapeLength S D N z), 𝔼 u : Bits (bits z),
        Indexed.diff (draw p D N A z a f (message S z ((S.pairs z).run a).value.2)
          (List.ofFn ω) (List.ofFn x,List.ofFn y,List.ofFn t,List.ofFn u))) =
      Projection.mean S W D N A L z hd := by
  simp_rw [sample, Indexed.reference_law p D N A z hd]
  rfl

theorem fair_mask (z : ℕ) (x : (P z).SK) (g : Word → ℝ) :
    (𝔼 y : Bits (bits z), g ((List.ofFn y).zipWith Bool.xor (message S z x))) =
      𝔼 y : Bits (bits z), g (List.ofFn y) := by
  refine Fintype.expect_equiv (translate (S.e z x)) _ _ (fun y => ?_)
  rw [message, KeyLaw.xor_word, ScalarTransfer.add_comm]
  rfl

open Product.Indexed (window slot digits)

theorem calibrated (D N L : ℕ → ℕ) (A : Indexed.Family σ) (z : ℕ)
    (a f : Bits (S.pairs z).length) (hd : 0 < N z → 0 < D z) :
    (𝔼 ω : Bits (Indexed.size S D N q L z), 𝔼 x : Bits (S.pairs z).length,
      𝔼 y : Bits (S.pairs z).length, 𝔼 t : Bits (tapeLength S D N z),
      𝔼 u : Bits (bits z), Indexed.diff
        (draw p D N (Indexed.calibrate p D N L A) z a f
          (message S z ((S.pairs z).run a).value.2)
          (List.ofFn ω) (List.ofFn x,List.ofFn y,List.ofFn t,List.ofFn u))) =
      𝔼 x : Bits (digits (q z)), 𝔼 y : Bits (digits (q z)),
        (Projection.mean S W D N
          (A (window (q z) (List.ofFn x)) (slot (q z) (List.ofFn y))) L z hd)^2 :=
  (mean p D N _ _ z a f hd).trans (Indexed.square p D N L A z hd)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.MessageTable
end
