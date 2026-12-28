module

public import CslibFrontier.Foundations.Data.Finset.Expect
public import CslibFrontier.Probability.PMF.UniformEval
public import Proofs.BeeKEMVariants.D1.Embedding.Address
public import Proofs.BeeKEMVariants.D1.Simulation.Trials
public import Proofs.BeeKEM.PPT.Scalar.Record

@[expose] public section

-- The experiment uses products of several finite tables of random bits.
set_option synthInstance.maxSize 1024

namespace BeeKEMVariants.Dynamic.Embedding.Boolean

open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Replay.TaskBound Replay.Trials
open scoped BigOperators

local instance (priority := high) rawFinite
    {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) :
    Fintype (Raw S z) := inferInstance
local instance (priority := high) rawNonempty
    {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) :
    Nonempty (Raw S z) := inferInstance

section Path
variable {B : ℕ} {α β τ U : Type} (g : α → β) (T : Replay.Tree B β) (R : ℕ)

abbrev Layers (B : ℕ) (α : Type) (R h : ℕ) := Fin h → Tapes B α R

def roll : (p : List (Bool × Bool)) → {τ : Type} →
    Select B β → Sampler B β τ →
    Select B β × Sampler B β (Layers B α R p.length × τ)
  | [], _, u, f => (u, fun a d w ↦ f a d w.2)
  | (r,t) :: p, _, u, f =>
    let v := roll p (down T u r) (Trials.lift g u R (if t then high r else low r) f)
    (v.1, fun a d w ↦ v.2 a d ((fun i ↦ w.1 i.succ), w.1 0, w.2))

def rotate (n : ℕ) : ((Fin (n+1) → U) × τ) ≃ (Fin n → U) × U × τ where
  toFun w := ((fun i ↦ w.1 i.succ), w.1 0, w.2)
  invFun w := (Fin.cons w.2.1 w.1, w.2.2)
  left_inv w := by
    apply Prod.ext
    · funext i
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
    rfl
  right_inv w := by simp

variable [Fintype α] [Nonempty α] [Fintype τ] [Nonempty τ]

theorem roll_ok (p : List (Bool × Bool)) (u : Select B β)
    {F : Replay.Score B β} {f : Sampler B β τ} (hf : Samples F f) :
    (roll g T R p u f).1 = (follow g T R p u F).1 ∧
      Samples (follow g T R p u F).2 (roll g T R p u f).2 := by
  induction p generalizing τ u F with
  | nil =>
    refine ⟨rfl, ?_⟩
    intro a d
    rw [prod_mean]
    simp only [roll, follow, hf a d, Fintype.expect_const]
  | cons rt p ih =>
    obtain ⟨r,t⟩ := rt
    obtain ⟨path, ok⟩ := ih (down T u r) (hf.lift_ok g u R (if t then high r else low r))
    refine ⟨path, ?_⟩
    intro a d
    exact (Fintype.expect_equiv (rotate p.length) _ _ (fun _ ↦ rfl)).trans (ok a d)

def shorten {n H : ℕ} (h : n ≤ H) (f : Sampler B β (Layers B α R n × Unit)) :
    Sampler B β (Layers B α R H) :=
  fun b d w ↦ f b d (firstRows h w, ())

theorem shorten_ok {n H : ℕ} (h : n ≤ H) {F : Replay.Score B β}
    {f : Sampler B β (Layers B α R n × Unit)} (hf : Samples F f) :
    Samples F (shorten R h f) := by
  intro b d
  refine (firstRows_mean h (fun w : Layers B α R n ↦ bit (f b d (w,())))).trans ?_
  specialize hf b d
  rw [prod_mean] at hf
  simpa only [Fintype.expect_unique] using hf

end Path

variable {B R H : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type} (L : Program B (P z).PK (P z).SK (Bits (bits z)) A)
variable (G : Goal B A)

def root : Sampler B (MaterialAt P bits z) Unit :=
  fun _ d _ ↦ decide (Controller.win (primitive S z) L G d)

theorem root_ok : Samples (score (primitive S z) L G) (root S z L G) := by
  intro a d
  simp [root, bit, score]

def controller (a : Address B R H) {h : ℕ} (le : a.path.length ≤ h) :
    Select B (MaterialAt P bits z) ×
    Sampler B (MaterialAt P bits z) (Layers B (Raw S z) R h) :=
  let v := roll (generate S z) (tree (primitive S z) L) R a.path
    (choose (primitive S z) L G) (root S z L G)
  (v.1, shorten R le v.2)

theorem controller_ok (a : Address B R H) {h : ℕ} (le : a.path.length ≤ h) :
    (controller S z L G a le).1 = (task S z L R G a.path).1 ∧
    Samples (task S z L R G a.path).2 (controller S z L G a le).2 := by
  obtain ⟨path, ok⟩ := roll_ok (generate S z) (tree (primitive S z) L) R a.path
    (choose (primitive S z) L G) (root_ok S z L G)
  exact ⟨path, shorten_ok R le ok⟩

section Terminal
variable {τ : Type} (u : Select B (MaterialAt P bits z))
    (f : Sampler B (MaterialAt P bits z) τ) (r : Bool)

abbrev Pool3 (B : ℕ) := Pool S z B (Draws S z B)
abbrev TrialTape (B R : ℕ) (τ : Type) :=
  Pool3 S z B × Fixed B (Raw S z) R × τ

def box (v : Input (P z)) (b : Fin B) (y : Draws S z B) :=
  let m := payload S z L b (draw S z y)
  inject z (draw S z y) b r v.focus (BeeKEMVariants.xor m (S.key z v.tested))

def finish (a : EndPoint B R) (v : Input (P z)) (w : TrialTape S z B R τ) : Bool :=
  let T := tree (primitive S z) L
  match a with
  | .personal b q i =>
    let x := supply z (draw S z w.1.2.1) q v.recipient
    let y := box S z L r v b w.1.2.2
    realize f (Trials.leaf (generate S z) T u R r i (low r) b q (plain x) y)
      (toLocal i.isLt w.2.1, w.2.2)
  | .internal c j i =>
    let d := plain (draw S z w.1.1)
    let x := supply z (draw S z w.1.2.1) c v.recipient
    let b := (u (start d c 2 x)).getD c
    let y := box S z L r v b w.1.2.2
    realize f (Trials.inner (generate S z) T u R r i (low r) d c j x y)
      (toNested i.isLt j.isLt w.2.1, w.2.2)

variable [Fintype τ] [Nonempty τ] {F : Replay.Score B (MaterialAt P bits z)}
    {f : Sampler B (MaterialAt P bits z) τ}

theorem sameUniv {X : Type} {i j : Fintype X} :
    @Finset.univ X i = @Finset.univ X j := by
  rw [Subsingleton.elim i j]

theorem personal_mean (hf : Samples F f) (b q : Fin B) (i : Fin R) (v : Input (P z)) :
    (𝔼 w, bit (finish S z L u f r (.personal b q i) v w)) =
      probe S z L (personal S z L u F R r b q i) v := by
  rw [prod_mean, probe, Edge.test]
  let D := personal S z L u F R r b q i
  let readout := fun w : Draws S z B × Draws S z B ↦
    Edge.observe S z (context S z L D) v ((),w)
  trans (𝔼 w : Pool3 S z B, readout w.2)
  · refine expect_congr rfl fun w _ ↦ ?_
    exact hf.direct_fixed (generate S z) (tree (primitive S z) L) u R r i (low r) b q
      (plain (supply z (draw S z w.2.1) q v.recipient)) (box S z L r v b w.2.2) i.isLt
  rw [prod_mean]
  dsimp only
  rw [Fintype.expect_const]
  trans (𝔼 w : Pool S z B Unit, Edge.observe S z (context S z L D) v w)
  · conv_rhs => rw [prod_mean, Fintype.expect_unique]
  exact expect_congr sameUniv fun _ _ ↦ rfl

theorem internal_mean (hf : Samples F f) (c : Fin B) (j i : Fin R) (v : Input (P z)) :
    (𝔼 w, bit (finish S z L u f r (.internal c j i) v w)) =
      probe S z L (internal S z L u F R r c j i) v := by
  rw [prod_mean, probe, Edge.test]
  refine expect_congr sameUniv fun w _ ↦ ?_
  let d := plain (draw S z w.1)
  let x := supply z (draw S z w.2.1) c v.recipient
  let b := (u (start d c 2 x)).getD c
  exact hf.inside_fixed (generate S z) (tree (primitive S z) L) u R r i (low r) d
    c j x (box S z L r v b w.2.2) i.isLt j.isLt

end Terminal

abbrev Tape (B R H : ℕ) := TrialTape S z B R (Layers B (Raw S z) R H)

def runAt (a : Address B R H) {h : ℕ} (le : a.path.length ≤ h)
    (v : Input (P z)) (w : Tape S z B R h) : Bool :=
  let t := controller S z L G a le
  finish S z L t.1 t.2 a.side a.target v w

theorem runAt_mean (a : Address B R H) {h : ℕ} (le : a.path.length ≤ h)
    (v : Input (P z)) :
    (𝔼 w, bit (runAt S z L G a le v w)) = test S z L R G a v := by
  obtain ⟨same, ok⟩ := controller_ok S z L G a le
  simp only [runAt, test, same]
  cases a.target with
  | personal b q i => exact personal_mean S z L _ _ ok b q i v
  | internal c j i => exact internal_mean S z L _ _ ok c j i v

def run (a : Address B R H) := runAt S z L G a a.depth.le

theorem run_mean (a : Address B R H) (v : Input (P z)) :
    (𝔼 w, bit (run S z L G a v w)) = test S z L R G a v :=
  runAt_mean S z L G a a.depth.le v

structure BitLayout (X : Type) where
  size : ℕ
  parse : Bits size ≃ X

namespace BitLayout
variable {X Y : Type}

def word (n : ℕ) : BitLayout (Bits n) := ⟨n, Equiv.refl _⟩

def pair (x : BitLayout X) (y : BitLayout Y) : BitLayout (X × Y) :=
  ⟨x.size + y.size, (Product.cut x.size y.size).trans (x.parse.prodCongr y.parse)⟩

def rows (x : BitLayout X) (n : ℕ) : BitLayout (Fin n → X) :=
  ⟨n * x.size, (Product.vector n x.size).trans (Equiv.piCongrRight fun _ ↦ x.parse)⟩

def sides : (X × X) ≃ (Bool → X) where
  toFun p r := if r then p.2 else p.1
  invFun f := (f false, f true)
  left_inv _ := rfl
  right_inv f := by funext r; cases r <;> rfl

def both (x : BitLayout X) : BitLayout (Bool → X) :=
  ⟨(x.pair x).size, (x.pair x).parse.trans sides⟩

def bucket (l n : ℕ) : BitLayout (Bucket (Bits l) (Bits n)) :=
  (word l).pair ((word n).pair (((word l).pair (word n)).both))

def full (B R H l n : ℕ) :
    BitLayout (let α := Bucket (Bits l) (Bits n)
               (Coins B α × Coins B α × Coins B α) × Fixed B α R × Layers B α R H) :=
  let v := (bucket l n).rows B
  let u := v.rows (R-1)
  (v.pair (v.pair v)).pair ((u.pair u).pair ((v.rows R).rows H))

end BitLayout

def width (B R H l n : ℕ) := (BitLayout.full B R H l n).size

theorem width_eq (B R H l n : ℕ) :
    width B R H l n = (3 + 2 * (R-1) + H*R) * B * (3 * (l+n)) := by
  simp only [width, BitLayout.full, BitLayout.bucket, BitLayout.pair, BitLayout.word,
    BitLayout.both, BitLayout.rows]
  ring

theorem width_succ (B R H l n : ℕ) :
    width B R (H+1) l n = width B R H l n + R * B * (3 * (l+n)) := by
  rw [width_eq, width_eq]
  ring

abbrev count (B R H : ℕ) := width B R H (S.pairs z).length (bits z)

def unroll (B R H : ℕ) : Bits (count S z B R H) ≃ Tape S z B R H :=
  (BitLayout.full B R H (S.pairs z).length (bits z)).parse

def compact (a : Address B R H) (v : Input (P z))
    (t : Bits (count S z B R a.path.length)) : Bool :=
  runAt S z L G a le_rfl v (unroll S z B R a.path.length t)

theorem compact_mean (a : Address B R H) (v : Input (P z)) :
    (𝔼 t, bit (compact S z L G a v t)) = test S z L R G a v := by
  rw [← runAt_mean S z L G a le_rfl]
  exact Fintype.expect_equiv (unroll S z B R a.path.length) _ _ (fun _ ↦ rfl)

def fair (a : Address B R H) (v : Input (P z)) (t : Bits (count S z B R H)) : Bool :=
  run S z L G a v (unroll S z B R H t)

theorem fair_mean (a : Address B R H) (v : Input (P z)) :
    (𝔼 t, bit (fair S z L G a v t)) = test S z L R G a v := by
  rw [← run_mean]
  exact Fintype.expect_equiv (unroll S z B R H) _ _ (fun _ ↦ rfl)

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime PPT PPT.Frontier

theorem width_time {X : Type} {enc : X ↪ List Bool} {b r h l n : X → ℕ}
    (hb : ComputableInPolyTime b enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hl : ComputableInPolyTime l enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ width (b x) (r x) (h x) (l x) (n x)) enc encUnary := by
  simp only [width_eq]
  exact unary_mul' (unary_mul' (unary_add' (unary_add' (.const 3)
    (unary_mul' (.const 2) (unary_sub' hr (.const 1)))) (unary_mul' hh hr)) hb)
    (unary_mul' (.const 3) (unary_add' hl hn))

def reader (a : Address B R H) (v : Input (P z)) (t : PPT.Word) : Bool :=
  fair S z L G a v (KeyLaw.readBits (count S z B R H) t)

theorem reader_ofFn (a : Address B R H) (v : Input (P z)) (t : Bits (count S z B R H)) :
    reader S z L G a v (List.ofFn t) = fair S z L G a v t := by
  rw [reader, KeyLaw.readBits_ofFn]

theorem toss_mean (a : Address B R H) (v : Input (P z)) :
    (((PPT.toss (count S z B R H)).map (reader S z L G a v)) true).toReal =
      test S z L R G a v := by
  rw [toss_eq, BitString.uniformList, PMF.map_comp, ← fair_mean]
  change ((Cslib.Probability.PMF.uniformOfFintype (Bits (count S z B R H))).bind
    (fun t ↦ PMF.pure (reader S z L G a v (List.ofFn t))) true).toReal = _
  rw [PMF.uniformOfFintype_bind_apply_toReal, Fintype.expect_eq_sum_div_card]
  simp [reader_ofFn, bit, PMF.pure_apply, apply_ite ENNReal.toReal]

namespace BitLayout
variable {X Y : Type}

def render (x : BitLayout X) (u : X) : PPT.Word := List.ofFn (x.parse.symm u)

theorem render_parse (x : BitLayout X) (t : Bits x.size) :
    x.render (x.parse t) = List.ofFn t := by
  rw [render, Equiv.symm_apply_apply]

theorem pair_left (x : BitLayout X) (y : BitLayout Y) (u : X × Y) :
    ((x.pair y).render u).take x.size = x.render u.1 := by
  let t := (x.pair y).parse.symm u
  have h : x.parse (Product.cut x.size y.size t).1 = u.1 :=
    congrArg Prod.fst ((x.pair y).parse.apply_symm_apply u)
  exact (KeyLaw.split_left t).trans (congrArg List.ofFn (x.parse.eq_symm_apply.mpr h))

theorem pair_right (x : BitLayout X) (y : BitLayout Y) (u : X × Y) :
    ((x.pair y).render u).drop x.size = y.render u.2 := by
  let t := (x.pair y).parse.symm u
  have h : y.parse (Product.cut x.size y.size t).2 = u.2 :=
    congrArg Prod.snd ((x.pair y).parse.apply_symm_apply u)
  exact (KeyLaw.split_right t).trans (congrArg List.ofFn (y.parse.eq_symm_apply.mpr h))

theorem row_part (x : BitLayout X) {n : ℕ} (u : Fin n → X) (i : Fin n) :
    Product.part x.size i.val ((x.rows n).render u) = x.render (u i) := by
  let t := (x.rows n).parse.symm u
  have h : x.parse (Product.vector n x.size t i) = u i :=
    congrFun ((x.rows n).parse.apply_symm_apply u) i
  exact (ScalarTransfer.Record.Machine.vector_part t i).trans
    (congrArg List.ofFn (x.parse.eq_symm_apply.mpr h))

theorem bucket_size (l n : ℕ) : (bucket l n).size = 3 * (l+n) := by
  simp only [bucket, pair, word, both]
  ring
end BitLayout

def pathRow (m B R k i b : ℕ) (t : PPT.Word) : PPT.Word :=
  let v := B*m
  let u := (R-1)*v
  let body := (t.drop (v+(v+v))).drop (u+u)
  Product.part m b (Product.part v i (Product.part (R*v) k body))

theorem pathRow_time {X : Type} {enc : X ↪ List Bool} {m b r k i a : X → ℕ}
    {w : X → PPT.Word} (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ pathRow (m x) (b x) (r x) (k x) (i x) (a x) (w x))
      enc encBits := by
  have skip {p : X → PPT.Word} {n : X → ℕ}
      (hp : ComputableInPolyTime p enc encBits) (hn : ComputableInPolyTime n enc encUnary) :
      ComputableInPolyTime (fun x ↦ (p x).drop (n x)) enc encBits :=
    (bits_encList_polyTime encBool).2.comp
      ((dropUnary (encA := encBool) (encL := encList encBool)).comp
        (((bits_encList_polyTime encBool).1.comp hp).prod hn))
  have v := unary_mul' hb hm
  have u := unary_mul' (unary_sub' hr (.const 1)) v
  have body := skip (skip hw (unary_add' v (unary_add' v v))) (unary_add' u u)
  exact Product.part_time hm ha
    (Product.part_time v hi (Product.part_time (unary_mul' hr v) hk body))

theorem pathRow_eq (t : Bits (count S z B R H)) (k : Fin H) (i : Fin R) (b : Fin B) :
    pathRow (3 * ((S.pairs z).length + bits z)) B R k i b (List.ofFn t) =
      (BitLayout.bucket (S.pairs z).length (bits z)).render ((unroll S z B R H t).2.2 k i b) := by
  let x := BitLayout.bucket (S.pairs z).length (bits z)
  let v := x.rows B
  let u := v.rows (R-1)
  let p := v.pair (v.pair v)
  let q := (u.pair u).pair ((v.rows R).rows H)
  let tape := unroll S z B R H t
  rw [← BitLayout.bucket_size]
  change Product.part x.size b (Product.part v.size i (Product.part (v.rows R).size k
    (((List.ofFn t).drop p.size).drop (u.pair u).size))) = x.render (tape.2.2 k i b)
  have eq : List.ofFn t = (p.pair q).render tape := ((p.pair q).render_parse t).symm
  rw [eq, BitLayout.pair_right]
  dsimp only [q]
  rw [BitLayout.pair_right, BitLayout.row_part, BitLayout.row_part]
  exact BitLayout.row_part x _ b

end BeeKEMVariants.Dynamic.Embedding.Boolean
