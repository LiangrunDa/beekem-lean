import Scratch.BeeKEMPPT.Research.global.ScalarRate
import Scratch.BeeKEMPPT.Research.matrix.RecordWriter

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators

variable {P : ℕ → Suite} {bits m q r D N : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type}

def value (x : Bool) : ℝ := if x then 1 else 0
def diff (w : Bool × Bool) : ℝ := value w.1 - value w.2

def orient (w : Bool × Bool) (x : Bool) : Bool :=
  if w.1 then (!w.2 && x) else (w.2 && !x)

theorem orient_diff (w : Bool × Bool) (x y : Bool) :
    value (orient w x) - value (orient w y) = diff w * (value x - value y) := by
  obtain ⟨a,b⟩ := w
  cases a <;> cases b <;> cases x <;> cases y <;> norm_num [orient, value, diff]

def reference (S : Setup P bits) (C : PPT.Local) (D N : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (ω : Word) (v : Word × Word × Word × Word) : Bool × Bool :=
  let a := C.pair (z,v.1)
  let label := (C.pair (z,v.2.1)).1
  let row := Record.Machine.run S C D N (z,a.2,v.2.2.1)
  let score := fun u => Projection.score A z (D z) (N z) ω (label,a.1,row,u)
  (score (C.share (z,label,a.2)),score v.2.2.2)

theorem reference_value (p : Inputs S W m q r) (D N : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) (ω : Word)
    (x y : Bits (S.pairs z).length) (t : Bits (tapeLength S D N z)) (v : Bits (bits z)) :
    let a := ((S.pairs z).run x).value
    let label := ((S.pairs z).run y).value.1
    let actual := (S.key z) ((P z).share label a.2)
    let packet := row (Record.Machine.source S z (D z) (N z) t) a.2
    let score := project (Projection.model S W A z (D z) (N z) ω hd) label a.1 packet
    diff (reference S p.program D N A z ω
      (List.ofFn x,List.ofFn y,List.ofFn t,List.ofFn v)) = score actual - score v := by
  dsimp only [reference,diff]
  rw [p.good.keys z x, p.good.keys z y]
  dsimp only
  rw [p.good.share, Record.Machine.ok p D N]
  exact congrArg₂ (fun a b : ℝ => a-b)
    (Projection.score_write S W A z ω hd _ _ _ _) (Projection.score_write S W A z ω hd _ _ _ _)

theorem reference_law (p : Inputs S W m q r) (D N : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) (ω : Word) :
    (𝔼 x : Bits (S.pairs z).length, 𝔼 y : Bits (S.pairs z).length,
      𝔼 t : Bits (tapeLength S D N z), 𝔼 v : Bits (bits z),
        diff (reference S p.program D N A z ω
          (List.ofFn x,List.ofFn y,List.ofFn t,List.ofFn v))) =
      Projection.gap S W D N A z ω hd := by
  unfold Projection.gap Record.manyMean
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  let a := ((S.pairs z).run x).value
  let label := ((S.pairs z).run y).value.1
  let key := (S.key z) ((P z).share label a.2)
  refine Eq.trans ?_ (Record.seed_law (fun u => ((S.pairs z).run u).value)
    (fun u => ((S.coins z).run u).value) (Projection.model S W A z (D z) (N z) ω hd)
    label a.1 a.2 (Record.contrast key))
  refine expect_congr rfl fun t _ => ?_
  simp only [reference_value p D N A z hd ω, expect_sub_distrib, Fintype.expect_const]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed
