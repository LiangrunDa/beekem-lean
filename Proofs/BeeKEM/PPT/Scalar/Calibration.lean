module

public import Proofs.BeeKEM.PPT.Frontier.TallyEndpoints
public import Proofs.BeeKEM.Security.LivePublicReplay
public import Proofs.BeeKEM.PPT.Scalar.Observation
public import Proofs.BeeKEM.PPT.Scalar.Record
public import Proofs.BeeKEM.PPT.Scalar.Keys
public import Proofs.BeeKEM.Security.ResidualClose

@[expose] public section

set_option synthInstance.maxSize 1024

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

open IdealSecret Live Live.Wide Live.Wide.Select MeasureTheory Finset
open scoped BigOperators
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (finite finite_prod)

theorem finite_pi (I X : Type) [Fintype I] [DecidableEq I] [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    finite (I → X) = Measure.pi fun _ : I ↦ finite X := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [Measure.pi_singleton]
  simp [finite, ENNReal.inv_pow]

theorem lift {X Y : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ] {f : X → Y}
    (I : Type) [Fintype I] [DecidableEq I] (hf : MeasurePreserving f (finite X) μ) :
    MeasurePreserving (fun x : I → X ↦ f ∘ x) (finite (I → X))
      (Measure.pi fun _ : I ↦ μ) := by
  rw [finite_pi]
  exact measurePreserving_pi (fun _ : I ↦ finite X) (fun _ ↦ μ) (f := fun _ ↦ f) (fun _ ↦ hf)

theorem both {A B X Y : Type} [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {f : A → X} {g : B → Y} (hf : MeasurePreserving f (finite A) μ)
    (hg : MeasurePreserving g (finite B) ν) :
    MeasurePreserving (Prod.map f g) (finite (A × B)) (μ.prod ν) := by
  rw [← finite_prod]
  exact hf.prod hg

theorem mass {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] (E : Set X) :
    (finite X).real E = 𝔼 i, E.indicator (fun _ ↦ (1 : ℝ)) i := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Set.indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    measureReal_def, finite]
  rw [Measure.uniformOfFinset_apply, card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

abbrev Extra (m q h b c : ℕ) := (Index m q h → Bits b) × (Index m q h → Bits c)
abbrev RowBits (m q h b l c : ℕ) := (Bits l × Bits l) × (Fin h → Extra m q h b c)
abbrev DrawBits (m q h b l c : ℕ) :=
  (Address m q h → Bits l) × (Wide.Slot q → RowBits m q h b l c)
abbrev Trials (m q h b l c : ℕ) := DrawBits m q h b l c × Position.Prefix (Bits b) (q+1)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z m q h : ℕ)

abbrev Toss (S : Setup P bits) (z m q h : ℕ) :=
  DrawBits m q h (bits z) (S.pairs z).length (S.coins z).length

abbrev Trial (S : Setup P bits) (z m q h : ℕ) :=
  Trials m q h (bits z) (S.pairs z).length (S.coins z).length

def pair (u : Bits (S.pairs z).length) := ((S.pairs z).run u).value
def coin (u : Bits (S.coins z).length) := ((S.coins z).run u).value

def sample (u : Toss S z m q h) : Draw (P z) m q h :=
  (pair S z ∘ u.1, fun i ↦
    let v := u.2 i
    (((pair S z v.1.1).1, pair S z v.1.2), fun j ↦
      ((S.key z).symm ∘ (v.2 j).1, coin S z ∘ (v.2 j).2)))

theorem valid (u : Toss S z m q h) : Wide.Valid (S.K z) (sample S z m q h u) :=
  ⟨fun _ ↦ S.pointwise z _, fun _ ↦ S.pointwise z _⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

theorem sample_law :
    MeasurePreserving (sample S z m q h) (finite (Toss S z m q h)) (draws (S.S z) m q h) := by
  have hp : MeasurePreserving (pair S z) (finite (Bits (S.pairs z).length)) (S.S z).pairs :=
    Setup.exact_distribution _
  have hk : MeasurePreserving (S.key z).symm (finite (Bits (bits z))) (S.S z).keys :=
    Setup.exact_distribution (S.keys z)
  have hc : MeasurePreserving (coin S z) (finite (Bits (S.coins z).length)) (S.S z).coins :=
    Setup.exact_distribution _
  have hpk : MeasurePreserving Prod.fst (S.S z).pairs ((S.S z).pairs.map Prod.fst) :=
    ⟨measurable_fst, rfl⟩
  have head : MeasurePreserving _ _ (S.S z).root := both (hpk.comp hp) hp
  have extra : MeasurePreserving _ _ (Batch.Pool.extras (P := P z) (S.S z).keys
      (S.S z).coins (Wide.count m q h)) := both (lift (Index m q h) hk) (lift (Index m q h) hc)
  have row : MeasurePreserving _ _ (rowLaw (S.S z) m q h) := both head (lift (Fin h) extra)
  have hx := both (lift (Address m q h) hp) (lift (Wide.Slot q) row)
  exact hx

theorem side_law :
    MeasurePreserving
      (fun a : Trial S z m q h × Bits (bits z) ↦ ((sample S z m q h a.1.1, a.1.2), a.2))
      (finite _) (sideLaw (S.S z) (bits z) m q h) := by
  have hp : MeasurePreserving id (finite (Position.Prefix (Bits (bits z)) (q+1)))
      (Position.block (uniform (bits z)) (q+1)) := by
    unfold Position.Prefix
    rw [finite_pi]
    exact MeasurePreserving.id _
  have hx := both (both (sample_law S z m q h) hp) (MeasurePreserving.id (finite (Bits (bits z))))
  exact hx

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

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

end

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

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type}

abbrev Family (σ : Type) := ℕ → ℕ → Projection.Stages σ
abbrev Saved (σ : Type) := (ℕ × ℕ) × Word × σ

def digits (q : ℕ) := Nat.log 2 (q+2) + 1
def window (q : ℕ) (w : Word) := min (q+1) (ofBits w) + 1
def slot (q : ℕ) (w : Word) := min q (ofBits w)

def size (S : Setup P bits) (D N q L : ℕ → ℕ) (z : ℕ) : ℕ :=
  digits (q z) + (digits (q z) + (L z + (L z + refSize S D N z)))

def signal (S : Setup P bits) (C : PPT.Local) (D N L : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (w : Word) : Bool × Bool :=
  reference S C D N A z (w.take (L z)) (refTape S D N z (w.drop (L z)))

def calibrate (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ) :
    Projection.Stages (Saved σ) where
  plan x :=
    let z := x.1
    let v := segments (digits (q z)) (digits (q z)) (L z) x.2.1
    let k := window (q z) v.1
    let i := slot (q z) v.2.1
    let t := (A k i).plan (z,v.2.2.1,x.2.2)
    (((k,i),v.2.2.2,t.1),t.2)
  run x :=
    let s := x.2.1
    let a := A s.1.1 s.1.2
    orient (signal S p.program D N L a x.1 s.2.1) (a.run (x.1,s.2.2,x.2.2))

theorem signal_law (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Projection.Stages σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) :
    (𝔼 t : Bits (L z + refSize S D N z),
      diff (signal S p.program D N L A z (List.ofFn t))) =
      Projection.mean S W D N A L z hd := by
  refine (two (L z) (refSize S D N z) (fun ω w =>
    diff (reference S p.program D N A z ω (refTape S D N z w)))).trans ?_
  exact expect_congr rfl fun u _ => refTape_law p D N A z hd (List.ofFn u)

theorem calibrated_gap (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) (t : Word) :
    let v := segments (digits (q z)) (digits (q z)) (L z) t
    let a := A (window (q z) v.1) (slot (q z) v.2.1)
    Projection.gap S W D N (calibrate p D N L A) z t hd =
      diff (signal S p.program D N L a z v.2.2.2) * Projection.gap S W D N a z v.2.2.1 hd := by
  dsimp only
  rw [← refTape_law p, ← refTape_law p, mul_expect]
  refine expect_congr rfl fun y _ => ?_
  exact orient_diff _ _ _

theorem square (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) :
    Projection.mean S W D N (calibrate p D N L A) (size S D N q L) z hd =
      𝔼 x : Bits (digits (q z)), 𝔼 y : Bits (digits (q z)),
        (Projection.mean S W D N
          (A (window (q z) (List.ofFn x)) (slot (q z) (List.ofFn y))) L z hd)^2 := by
  unfold Projection.mean
  simp_rw [calibrated_gap p D N L A z hd]
  let g := fun v : Word × Word × Word × Word =>
    let a := A (window (q z) v.1) (slot (q z) v.2.1)
    diff (signal S p.program D N L a z v.2.2.2) * Projection.gap S W D N a z v.2.2.1 hd
  refine (four (digits (q z)) (digits (q z)) (L z) (L z + refSize S D N z) g).trans ?_
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  let a := A (window (q z) (List.ofFn x)) (slot (q z) (List.ofFn y))
  change (𝔼 ω : Bits (L z), 𝔼 t : Bits (L z + refSize S D N z),
    diff (signal S p.program D N L a z (List.ofFn t)) *
      Projection.gap S W D N a z (List.ofFn ω) hd) = _
  simp_rw [← expect_mul, signal_law p D N L a z hd]
  rw [← mul_expect, pow_two]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Family σ}

abbrev indices := encProd encUnary encUnary

structure Time (s : σ ↪ Word) (A : Family σ) : Prop where
  plan : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × (ℕ × Word × Word × Word) => (A x.1.1 x.1.2).plan x.2)
    (encProd indices (encProd encUnary (encProd encBits (encProd encBits encBits))))
    (encProd s (encList encUnary))
  run : ComputableInPolyTime
    (fun x : (ℕ × ℕ) × (ℕ × σ × Word × Word × Word × Word) => (A x.1.1 x.1.2).run x.2)
    (encProd indices (encProd encUnary (encProd s
      (encProd encBits (encProd encBits (encProd encBits encBits)))))) encBool

abbrev save (s : σ ↪ Word) := encProd indices (encProd encBits s)

section Flow

variable {X : Type} {e : X ↪ Word} {z d n : X → ℕ} {idx : X → ℕ × ℕ}
    {ω x y record key v : X → Word}

theorem score_time (ht : Time s A) (hi : ComputableInPolyTime idx e indices)
    (hz : ComputableInPolyTime z e encUnary)
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hω : ComputableInPolyTime ω e encBits) (hx : ComputableInPolyTime x e encBits)
    (hy : ComputableInPolyTime y e encBits) (hr : ComputableInPolyTime record e encBits)
    (hu : ComputableInPolyTime key e encBits) :
    ComputableInPolyTime (fun a => Projection.score (A (idx a).1 (idx a).2)
      (z a) (d a) (n a) (ω a) (x a,y a,record a,key a)) e encBool := by
  have front := Fields.left_time hr
  have t := ht.plan.comp (hi.prod (hz.prod (hω.prod (hx.prod (Fields.left_time front)))))
  have chosen := Projection.selected_time hd hn t.snd' (Fields.right_time hr)
  exact ht.run.comp (hi.prod (hz.prod
    (t.fst'.prod ((Fields.right_time front).prod (hy.prod (chosen.prod hu))))))

theorem signal_time (p : Inputs S W m q r) (ht : Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hi : ComputableInPolyTime idx e indices) (hz : ComputableInPolyTime z e encUnary)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun a =>
      signal S p.program D N L (A (idx a).1 (idx a).2) (z a) (v a)) e (encProd encBool encBool) := by
  have w := take_time hv (hL.comp hz)
  have rest := Machine.skip_time hv (hL.comp hz)
  have l := p.size.pairs.comp hz
  have u := segments_time l l ((Record.Machine.hl p hD hN).comp hz) rest
  have key := p.good.time.pair.comp (hz.prod u.fst')
  have label := (p.good.time.pair.comp (hz.prod u.snd'.fst')).fst'
  have shared := p.good.time.share.comp (hz.prod (label.prod key.snd'))
  have recd := (Record.Machine.time p hD hN).comp (hz.prod (key.snd'.prod u.snd'.snd'.fst'))
  exact (score_time ht hi hz (hD.comp hz) (hN.comp hz) w label key.fst' recd shared).prod
    (score_time ht hi hz (hD.comp hz) (hN.comp hz) w label key.fst' recd u.snd'.snd'.snd')

theorem digits_time (hq : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a => digits (n a)) e encUnary :=
  unary_add' (unary_log_two.comp (unary_add' hq (.const 2))) (.const 1)

end Flow

theorem size_time (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    ComputableInPolyTime (size S D N q L) encUnary encUnary := by
  have w := digits_time p.size.queries
  have l := p.size.pairs
  have s := unary_add' l (unary_add' l (unary_add' (Record.Machine.hl p hD hN) p.size.secret))
  exact unary_add' w (unary_add' w (unary_add' hL (unary_add' hL s)))

theorem calibrate_time (p : Inputs S W m q r) (ht : Time s A)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary) :
    Projection.Time (save s) (calibrate p D N L A) := by
  constructor
  · let e := encProd encUnary (encProd encBits (encProd encBits encBits))
    have x : ComputableInPolyTime (@id (ℕ × Word × Word × Word)) e e := id'
    have z := x.fst'
    have bound := p.size.queries.comp z
    have w := digits_time bound
    have u := segments_time w w (hL.comp z) x.snd'.fst'
    have k := unary_add' (binary_min_unary' (unary_add' bound (.const 1))
      (bitsToNat.comp u.fst')) (.const 1)
    have i := binary_min_unary' bound (bitsToNat.comp u.snd'.fst')
    have ki := k.prod i
    have t := ht.plan.comp (ki.prod (z.prod (u.snd'.snd'.fst'.prod x.snd'.snd')))
    exact (ki.prod (u.snd'.snd'.snd'.prod t.fst')).prod t.snd'
  · let tail := encProd encBits (encProd encBits (encProd encBits encBits))
    have z := ComputableInPolyTime.fst encUnary (encProd (save s) tail)
    have x := ComputableInPolyTime.snd encUnary (encProd (save s) tail)
    have st := x.fst'
    have w := signal_time p ht hD hN hL st.fst' z st.snd'.fst'
    have v := ht.run.comp (st.fst'.prod (z.prod (st.snd'.snd'.prod x.snd')))
    exact w.fst'.ite (bool_and.comp ((bool_not.comp w.snd').prod v))
      (bool_and.comp (w.snd'.prod (bool_not.comp v)))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (rank)
open scoped BigOperators NNReal ENNReal

def count (q : ℕ) := dyadicSize (q+2) * dyadicSize (q+2)

theorem hit {q i : ℕ} (hi : i ≤ q + 2) :
    ∃ x : Bits (digits q), ofBits (List.ofFn x) = i := by
  let j : Fin (2^(digits q)) := ⟨i,hi.trans_lt (lt_dyadicSize (q+2))⟩
  refine ⟨(rank _).symm j,?_⟩
  rw [rank_word,Equiv.apply_symm_apply]

theorem joint_bound {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ)
    (x : α) (y : β) :
    (f x y)^2 ≤ ((Fintype.card α * Fintype.card β : ℕ) : ℝ) *
      (𝔼 u : α, 𝔼 v : β, (f u v)^2) := by
  let g := fun t : α × β => (f t.1 t.2)^2
  have bound := single_le_sum (s := univ) (f := g)
    (fun j _ => sq_nonneg (f j.1 j.2)) (mem_univ (x,y))
  rw [← Fintype.card_mul_expect, uniform_product g, Fintype.card_prod] at bound
  exact bound

theorem entry (q : ℕ) (f : ℕ → ℕ → ℝ) {k i : ℕ}
    (hk : 1 ≤ k) (upper : k ≤ q+2) (hi : i ≤ q) :
    (f k i)^2 ≤ (count q : ℝ) * (𝔼 x : Bits (digits q), 𝔼 y : Bits (digits q),
      f (window q (List.ofFn x)) (slot q (List.ofFn y)) ^ 2) := by
  obtain ⟨x,hx⟩ := hit (q := q) (i := k-1) (by omega)
  obtain ⟨y,hy⟩ := hit (q := q) (i := i) (by omega)
  have xk : window q (List.ofFn x) = k := by
    rw [window,hx,min_eq_right (by omega),Nat.sub_add_cancel hk]
  have yi : slot q (List.ofFn y) = i := by rw [slot,hy,min_eq_right hi]
  have h := joint_bound (fun u v : Bits (digits q) =>
    f (window q (List.ofFn u)) (slot q (List.ofFn v))) x y
  rw [xk, yi, IdealSecret.card] at h
  exact h

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Family σ}

theorem count_poly (hq : ComputableInPolyTime q encUnary encUnary) :
    PolynomiallyBounded (fun z => count (q z)) := by
  have h := dyadicSize_polynomiallyBounded.comp (unary_add' hq (.const 2)).polynomiallyBounded
  exact h.mul h

theorem each (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z)
    (small : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
      (calibrate p D N L A) (size S D N q L) z (hd z)‖₊)) :
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ z k i, 1 ≤ k → k ≤ q z+2 → i ≤ q z →
        ‖Projection.mean S W D N (A k i) L z (hd z)‖₊ ≤ ε z := by
  refine ⟨_,(small.polynomiallyBounded_mul (count_poly p.size.queries)).sqrt,?_⟩
  intro z k i hk upper hi
  apply NNReal.le_sqrt_iff_sq_le.mpr
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_natCast,
    coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))
  rw [square p D N L A z (hd z)]
  exact entry (q z) (fun w j => Projection.mean S W D N (A w j) L z (hd z)) hk upper hi

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Residual (magnitude)
open Oracle.RandomBits (clipped clipped_pos clipped_le)
open scoped BigOperators NNReal ENNReal

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Family σ}

def total (S : Setup P bits) (W : Wire P) (D N q L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z) (z k : ℕ) : ℝ :=
  ∑ i : Live.Wide.Slot (q z), Projection.mean S W D N (A k i.val) L z (hd z)

theorem windows (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z)
    (small : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
      (calibrate p D N L A) (size S D N q L) z (hd z)‖₊)) :
    WindowSmall q (fun z k => |total S W D N q L A hd z k|) := by
  obtain ⟨ε,hε,bound⟩ := each p D N L A hd small
  have hq := (unary_add' p.size.queries (.const 1)).polynomiallyBounded
  have h := (PPT.negligible_iff _).mp (hε.polynomiallyBounded_mul hq)
  refine ⟨fun z => (((q z+1 : ℕ) : ℝ≥0) * ε z : ℝ≥0),?_,?_⟩
  · simpa only [ENNReal.coe_nnreal_eq] using h
  intro z k hk upper
  unfold total
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (ε z : ℝ)) ?_).trans_eq ?_
  · intro i _
    have e := NNReal.coe_le_coe.mpr (bound z k i.val hk upper (Nat.le_of_lt_succ i.isLt))
    simpa only [coe_nnNorm, Real.norm_eq_abs] using e
  simp only [sum_const, card_univ, Live.Wide.Slot, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast]

theorem positives (p : Inputs S W m q r) (D N L : ℕ → ℕ) (A : Family σ)
    (hd : ∀ z, 0 < N z → 0 < D z)
    (small : Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N
      (calibrate p D N L A) (size S D N q L) z (hd z)‖₊)) :
    UniformSmall (magnitude (fun z k => total S W D N q L A hd z (clipped q z k))) := by
  obtain ⟨ε,hε,bound⟩ := windows p D N L A hd small
  exact ⟨_,hε, fun z k hk => ENNReal.ofReal_le_ofReal
    (bound z _ (clipped_pos q z hk) (clipped_le q z k))⟩

theorem of_single (p : Inputs S W m q r)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hd : ∀ z, 0 < N z → 0 < D z) (hA : Time s A)
    (single : ∀ {τ : Type} {e : τ ↪ Word} {B : Projection.Stages τ} {u : ℕ → ℕ},
      Projection.Time e B → ComputableInPolyTime u encUnary encUnary →
      Cslib.Crypto.Negligible (fun z => ‖Projection.mean S W D N B u z (hd z)‖₊)) :
    UniformSmall (magnitude (fun z k => total S W D N q L A hd z (clipped q z k))) :=
  positives p D N L A hd (single (calibrate_time p hA hD hN hL) (size_time p hD hN hL))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Indexed

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

open IdealSecret Live PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Original (Extra RowBits DrawBits Trials)
open scoped BigOperators

abbrev extraWidth (n b c : ℕ) := n*b + n*c
abbrev rowWidth (n h b l c : ℕ) := (l+l) + h*extraWidth n b c
abbrev drawWidth (n q h b l c : ℕ) := n*l + (q+1)*rowWidth n h b l c
abbrev width (n q h b l c r : ℕ) := r + (drawWidth n q h b l c + (q+1)*b)

section Fixed

variable (m q h b l c : ℕ)

def extras : Bits (extraWidth (Wide.count m q h) b c) ≃ Extra m q h b c :=
  let n := Wide.count m q h
  (cut (n*b) (n*c)).trans ((vector n b).prodCongr (vector n c))

def oneRow : Bits (rowWidth (Wide.count m q h) h b l c) ≃ RowBits m q h b l c :=
  let w := extraWidth (Wide.count m q h) b c
  (cut (l+l) (h*w)).trans ((cut l l).prodCongr
    ((vector h w).trans (Equiv.arrowCongr (Equiv.refl _) (extras m q h b c))))

def draw : Bits (drawWidth (Wide.count m q h) q h b l c) ≃ DrawBits m q h b l c :=
  let n := Wide.count m q h
  let w := rowWidth n h b l c
  (cut (n*l) ((q+1)*w)).trans
    (((vector n l).trans (Equiv.arrowCongr (Wide.code m q h).symm (Equiv.refl _))).prodCongr
      ((vector (q+1) w).trans (Equiv.arrowCongr (Equiv.refl _) (oneRow m q h b l c))))

def trial : Bits (drawWidth (Wide.count m q h) q h b l c + (q+1)*b) ≃ Trials m q h b l c :=
  let w := drawWidth (Wide.count m q h) q h b l c
  (cut w ((q+1)*b)).trans ((draw m q h b l c).prodCongr
    ((vector (q+1) b).trans (Equiv.arrowCongr (Oracle.RandomBits.number (q+1)).symm (Equiv.refl _))))

def split (r : ℕ) : Bits (width (Wide.count m q h) q h b l c r) ≃ Bits r × Trials m q h b l c :=
  (cut r _).trans ((Equiv.refl _).prodCongr (trial m q h b l c))

end Fixed

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def length (S : Setup P bits) (m q h r : ℕ → ℕ) (z : ℕ) :=
  width (Wide.count (m z) (q z) (h z)) (q z) (h z) (bits z)
    (S.pairs z).length (S.coins z).length (r z)

def join (S : Setup P bits) (z : ℕ) {m q h r : ℕ} (a : Bits r) (w : Record.Original.Trial S z m q h) : Word :=
  List.ofFn ((split m q h (bits z) (S.pairs z).length (S.coins z).length r).symm (a,w))

theorem count_time (p : Inputs S W m q r) (hh : ComputableInPolyTime h encUnary encUnary) :
    ComputableInPolyTime (fun z => Wide.count (m z) (q z) (h z)) encUnary encUnary := by
  have layer := unary_mul' (unary_add' p.size.queries (.const 1)) hh
  exact unary_add' (unary_add' p.size.members (.const 1)) (unary_add' layer layer)

theorem length_time (p : Inputs S W m q r) (hh : ComputableInPolyTime h encUnary encUnary) :
    ComputableInPolyTime (length S m q h r) encUnary encUnary := by
  have n := count_time p hh
  have a := unary_add' p.size.queries (.const 1)
  have l := p.size.pairs
  have b := p.size.secret
  have extra := unary_add' (unary_mul' n b) (unary_mul' n p.size.coins)
  have one := unary_add' (unary_add' l l) (unary_mul' hh extra)
  have raw := unary_add' (unary_mul' n l) (unary_mul' a one)
  exact unary_add' p.size.privateBits (unary_add' raw (unary_mul' a b))

theorem split_law {α β : Type} [Fintype α] [Fintype β] {l : ℕ}
    (e : Bits l ≃ α × β) (g : Word → ℝ) :
    (𝔼 t : Bits l, g (List.ofFn t)) = 𝔼 a : α, 𝔼 w : β, g (List.ofFn (e.symm (a,w))) := by
  refine Eq.trans ?_ (uniform_product (fun x => g (List.ofFn (e.symm x))))
  exact Fintype.expect_equiv e _ _ fun t => by rw [Equiv.symm_apply_apply]

theorem mean (S : Setup P bits) (m q h r : ℕ → ℕ) (z : ℕ) (g : Word → ℝ) :
    (𝔼 t : Bits (length S m q h r z), g (List.ofFn t)) =
      𝔼 a : Bits (r z), 𝔼 w : Record.Original.Trial S z (m z) (q z) (h z), g (join S z a w) := by
  exact split_law (split (m z) (q z) (h z) (bits z) (S.pairs z).length (S.coins z).length (r z)) g

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

open IdealSecret Live PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Original (pair coin)
open scoped BigOperators

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

theorem total (S : Setup P bits) (W : Wire P) (m q h r D N : ℕ → ℕ)
    (A : Indexed.Family σ) (hd : ∀ z, 0 < N z → 0 < D z) (z k : ℕ) :
    Indexed.total S W D N q (length S m q h r) A hd z k =
      𝔼 a : Bits (r z), ∑ j : Wide.Slot (q z),
      𝔼 w : Record.Original.Trial S z (m z) (q z) (h z),
      𝔼 t : Bits (S.pairs z).length, 𝔼 u : Bits (S.pairs z).length,
        Record.selected (S.key z) (pair S z) (coin S z)
          (Projection.model S W (A k j.val) z (D z) (N z) (join S z a w) (hd z))
          (pair S z t).1 (pair S z u).1 (pair S z u).2 := by
  unfold Indexed.total
  rw [expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold Projection.mean
  refine (mean S m q h r z
    (fun v => Projection.gap S W D N (A k i.val) z v (hd z))).trans ?_
  refine expect_congr rfl fun a _ => expect_congr rfl fun w _ => ?_
  unfold Projection.gap Record.manyMean
  rw [expect_comm]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

open IdealSecret Live PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Original (Trials)
open Record.Machine (vector_part)
open KeyLaw (split_left split_right)

abbrev Data := (Word × Word) × (Word × Word) × (Word × Word) × Word
abbrev code : Data ↪ Word :=
  let pair := encProd encBits encBits
  encProd pair (encProd pair (encProd pair encBits))

def fetch (n q h b l c r : ℕ) (ω : Word) (i j x : ℕ) : Data :=
  let u := ω.drop r
  let t := u.take (drawWidth n q h b l c)
  let slot := part (rowWidth n h b l c) i (t.drop (n*l))
  let pair := slot.take (l+l)
  let extra := part (extraWidth n b c) j (slot.drop (l+l))
  ((ω.take r,part l x (t.take (n*l))), (pair.take l,pair.drop l),
    (part b x (extra.take (n*b)),part c x (extra.drop (n*b))),
    part b i (u.drop (drawWidth n q h b l c)))

variable {m q h b l c r : ℕ}

def fields (a : Bits r) (w : Trials m q h b l c) (i : Wide.Slot q) (j : Fin h)
    (x : Wide.Index m q h) : Data :=
  ((List.ofFn a,List.ofFn (w.1.1 ((Wide.code m q h).symm x))),
    (List.ofFn (w.1.2 i).1.1,List.ofFn (w.1.2 i).1.2),
    (List.ofFn (((w.1.2 i).2 j).1 x),List.ofFn (((w.1.2 i).2 j).2 x)),
    List.ofFn (w.2 ((Oracle.RandomBits.number (q+1)).symm i)))

theorem fetch_value (t : Bits (width (Wide.count m q h) q h b l c r))
    (i : Wide.Slot q) (j : Fin h) (x : Wide.Index m q h) :
    fetch (Wide.count m q h) q h b l c r (List.ofFn t) i.val j.val x.val =
      fields (split m q h b l c r t).1 (split m q h b l c r t).2 i j x := by
  simp only [fetch, width, drawWidth, rowWidth, extraWidth, split_left, split_right, vector_part]
  unfold fields
  refine Prod.ext (Prod.ext rfl ?_) rfl
  let n := Wide.count m q h
  let u := (cut r (drawWidth n q h b l c + (q+1)*b) t).2
  let d := (cut (drawWidth n q h b l c) ((q+1)*b) u).1
  let a := (cut (n*l) ((q+1)*rowWidth n h b l c) d).1
  exact congrArg (fun y => List.ofFn (vector n l a y)) ((Wide.code m q h).apply_symm_apply x).symm

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem fetch_join (S : Setup P bits) (z : ℕ) (a : Bits r)
    (w : Record.Original.Trial S z m q h) (i : Wide.Slot q) (j : Fin h)
    (x : Wide.Index m q h) :
    fetch (Wide.count m q h) q h (bits z) (S.pairs z).length (S.coins z).length r
      (join S z a w) i.val j.val x.val = fields a w i j x := by
  unfold join
  rw [fetch_value, Equiv.apply_symm_apply]

theorem fetch_time {m q h r : ℕ → ℕ} (p : Inputs S W m q r)
    (hh : ComputableInPolyTime h encUnary encUnary)
    {X : Type} {e : X ↪ Word} {z i j x : X → ℕ} {ω : X → Word}
    (hz : ComputableInPolyTime z e encUnary) (hw : ComputableInPolyTime ω e encBits)
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun v => fetch (Wide.count (m (z v)) (q (z v)) (h (z v))) (q (z v))
      (h (z v)) (bits (z v)) (S.pairs (z v)).length (S.coins (z v)).length
      (r (z v)) (ω v) (i v) (j v) (x v)) e code := by
  have n := (count_time p hh).comp hz
  have l := p.size.pairs.comp hz
  have c := p.size.coins.comp hz
  have b := p.size.secret.comp hz
  have t := p.size.privateBits.comp hz
  have a := unary_mul' n l
  have k := unary_mul' n b
  have extra := unary_add' k (unary_mul' n c)
  have both := unary_add' l l
  have row := unary_add' both (unary_mul' (hh.comp hz) extra)
  have draw := unary_add' a (unary_mul' (unary_add' (p.size.queries.comp hz) (.const 1)) row)
  have u := Machine.skip_time hw t
  have v := take_time u draw
  have slot := part_time row hi (Machine.skip_time v a)
  have pair := take_time slot both
  have item := part_time extra hj (Machine.skip_time slot both)
  exact ((take_time hw t).prod (part_time l hx (take_time v a))).prod
    (((take_time pair l).prod (Machine.skip_time pair l)).prod
      (((part_time b hx (take_time item k)).prod (part_time c hx (Machine.skip_time item k))).prod
        (part_time b hi (Machine.skip_time u draw))))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

end
