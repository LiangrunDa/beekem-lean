module

public import Proofs.BeeKEMVariants.D1.Retry.Inside

@[expose] public section

namespace BeeKEMVariants.Dynamic.Replay.Trials

open Finset BeeKEM.Retry
open scoped BigOperators

variable {A X Y α β τ : Type} {B : ℕ}

def scan (u : A → Option X) : (n : ℕ) → (Fin n → A) → Option X
  | 0, _ => none
  | n+1, w =>
    match u (w 0) with
    | some x => some x
    | none => scan u n (fun i ↦ w i.succ)

theorem scan_cons (u : A → Option X) {n : ℕ} (a : A) (w : Fin n → A) :
    scan u (n+1) (Fin.cons a w) =
      match u a with
      | some x => some x
      | none => scan u n w := by
  rw [scan]
  simp

theorem scan_none (u : A → Option X) (n : ℕ) (w : Fin n → A) :
    scan u n w = none ↔ ∀ j, u (w j) = none := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, Fin.forall_fin_succ]
    cases h : u (w 0) <;> simp [ih]

section Average
variable [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem cons_mean {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    (𝔼 w, f w) = 𝔼 a, 𝔼 w : Fin n → A, f (Fin.cons a w) := by
  rw [← expect_product', univ_product_univ]
  symm
  exact Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) ↦ A)) _ _ (fun _ ↦ rfl)

theorem scan_mean (u : A → Option X) (f : X → ℝ) (c : ℝ) (n : ℕ) :
    (𝔼 w, (scan u n w).elim c f) = first u f n + (1-mass u)^n*c := by
  induction n with
  | zero => simp [scan, first]
  | succ n ih =>
    rw [cons_mean]
    calc
      _ = step u f (first u f n + (1-mass u)^n*c) := by
        unfold step
        refine expect_congr rfl fun a _ ↦ ?_
        simp only [scan_cons]
        cases h : u a with
        | none => exact ih
        | some x => exact Fintype.expect_const _
      _ = _ := by
        rw [first, step_eq, step_eq u f (first u f n),pow_succ]
        ring

theorem scan_first (u : A → Option X) (f : X → ℝ) (n : ℕ) :
    (𝔼 w, (scan u n w).elim 0 f) = first u f n := by
  rw [scan_mean, mul_zero, add_zero]

theorem fail_mean (u : A → Option X) (n : ℕ) (c : ℝ) :
    (𝔼 w, if (scan u n w).isNone then c else 0) = (1-mass u)^n*c := by
  have zero (i : ℕ) : first u (fun _ ↦ 0) i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [first,ih,step]
      refine Eq.trans (expect_congr rfl (g := fun _ ↦ (0:ℝ)) ?_) (Fintype.expect_const _)
      intro a _
      cases u a <;> rfl
  rw [← zero_add ((1-mass u)^n*c), ← zero n, ← scan_mean]
  refine expect_congr rfl fun w _ ↦ ?_
  cases scan u n w <;> simp [zero]
end Average

abbrev Tapes (B : ℕ) (α : Type) (R : ℕ) := Fin R → Coins B α
abbrev Local (B : ℕ) (α : Type) (R i : ℕ) :=
  Tapes B α i × Tapes B α (R-1-i)
abbrev Nested (B : ℕ) (α : Type) (R i j : ℕ) := Tapes B α j × Local B α R i
abbrev Hit (B : ℕ) (β : Type) := Option (Fin B × Env B β)
abbrev Sampler (B : ℕ) (β τ : Type) := Fin B → Env B β → τ → Bool

variable (g : α → β) (T : Tree B β) (sel : Select B β) (F : Score B β)
  (R : ℕ) (r : Bool) (i : ℕ) (s : Rule) (b q : Fin B) (d : Env B β)

def failed (w : Tapes B α i) : Bool :=
  (scan (attempt g sel b s d) i w).isNone

def retry (w : Tapes B α R) : Hit B β :=
  (scan (attempt g sel b s d) R w).map (fun e ↦ (b,e))

def resume (w : Tapes B α R) : Hit B β :=
  (sel d).bind (fun a ↦ retry g sel R s a d w)

def one (y : Coins B β) (w : Local B α R i) : Hit B β :=
  if failed g sel i (low r) b d w.1 then
    match trial sel b s d y with
    | some e => some (b,e)
    | none => retry g sel (R-1-i) (high r) b d w.2
  else none

def leaf (y : Coins B β) (w : Local B α R i) : Hit B β :=
  if keyed T sel r b q d then one g sel R r i s b d y w else none

def next (y : Coins B β) (w : Local B α R i) : Hit B β :=
  (sel d).bind (fun a ↦ one g sel R r i s a d y w)

def inner (a : Fin B) (j : ℕ) (x y : Coins B β) (w : Nested B α R i j) : Hit B β :=
  if down T sel r d = some a then
    if failed g (down T sel r) j 2 a d w.1 then
      (trial (down T sel r) a 2 d x).bind (fun e ↦ next g sel R r i s e y w.2)
    else none
  else none

def observe (f : Sampler B β τ) (v : Hit B β) (u : τ) : Bool :=
  match v with
  | none => false
  | some (a,e) => f a e u

def realize (f : Sampler B β τ) (j : Y → Hit B β) (w : Y × τ) : Bool :=
  observe f (j w.1) w.2

def lift (f : Sampler B β τ) : Sampler B β (Tapes B α R × τ) :=
  fun _ e ↦ realize f (resume g sel R s e)

def pureScore (f : Fin B → Env B β → Bool) : Sampler B β Unit :=
  fun a e _ ↦ f a e

def directDraw (f : Sampler B β τ) (w : Coins B α × Local B α R i × τ) : Bool :=
  realize f (leaf g T sel R r i s b q d (g ∘ w.1)) w.2

def insideDraw (a : Fin B) (j : ℕ) (f : Sampler B β τ)
    (w : Coins B α × Coins B α × Nested B α R i j × τ) : Bool :=
  realize f (inner g T sel R r i s d a j (g ∘ w.1) (g ∘ w.2.1)) w.2.2

def encoded (f : Sampler B β τ) : Sampler B α τ :=
  fun a e ↦ f a (encode g e)

noncomputable def payout (v : Hit B β) : ℝ := v.elim 0 (fun t ↦ F t.1 t.2)
theorem payout_none : payout F none = 0 := rfl
theorem payout_some : payout F (some (b,d)) = F b d := rfl

noncomputable def bit (z : Bool) : ℝ := if z then 1 else 0
def Samples [Fintype τ] (f : Sampler B β τ) : Prop :=
  ∀ a e, (𝔼 u, bit (f a e u)) = F a e

theorem prod_mean [Fintype A] [Fintype Y] (f : A × Y → ℝ) :
    (𝔼 w, f w) = 𝔼 p, 𝔼 u, f (p,u) := by
  rw [← expect_product', univ_product_univ]

theorem guarded [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
    (u : A → Option X) (n : ℕ) (f : Y → Hit B β) :
    (𝔼 w : (Fin n → A) × Y,
      payout F (if (scan u n w.1).isNone then f w.2 else none)) =
    (1-mass u)^n * 𝔼 y, payout F (f y) := by
  rw [prod_mean, ← fail_mean]
  refine expect_congr rfl fun w _ ↦ ?_
  by_cases h : (scan u n w).isNone <;> simp [h, payout_none]

theorem pure_samples (f : Fin B → Env B β → Bool) :
    Samples (fun a e ↦ bit (f a e)) (pureScore f) := by
  intro a e
  exact Fintype.expect_const _

theorem Samples.mean [Fintype τ] [Nonempty τ] [Fintype Y]
    {F : Score B β} {f : Sampler B β τ} (hf : Samples F f) (j : Y → Hit B β) :
    (𝔼 w, bit (realize f j w)) = 𝔼 t, payout F (j t) := by
  rw [prod_mean]
  refine expect_congr rfl fun w _ ↦ ?_
  simp only [realize]
  cases j w with
  | none => exact Fintype.expect_const _
  | some a => exact hf a.1 a.2

variable [Fintype α] [Nonempty α]

theorem weight_mean :
    (𝔼 w, bit (failed g sel i s b d w)) = weight g sel i s b d := by
  exact (fail_mean (attempt g sel b s d) i 1).trans (mul_one _)

theorem retry_mean :
    (𝔼 w, payout F (retry g sel R s b d w)) = restart g sel F R s b d := by
  rw [restart, ← scan_first]
  refine expect_congr rfl fun w _ ↦ ?_
  unfold retry
  cases scan (attempt g sel b s d) R w <;> rfl

theorem resume_mean (a : Fin B) :
    (𝔼 w, payout F (resume g sel R s d w)) = returnTo g sel F R s a d := by
  unfold resume returnTo
  cases sel d with
  | none => exact Fintype.expect_const _
  | some k => exact retry_mean g sel F R s k d

theorem one_mean (y : Coins B β) :
    (𝔼 w, payout F (one g sel R r i s b d y w)) = stage g sel F R r i s b d y := by
  unfold one stage
  cases trial sel b s d y with
  | none =>
    refine (guarded F (attempt g sel b (low r) d) i
      (retry g sel (R-1-i) (high r) b d)).trans ?_
    exact congrArg (_ * ·) (retry_mean g sel F (R-1-i) (high r) b d)
  | some e =>
    refine (guarded F (attempt g sel b (low r) d) i
      (fun _ : Tapes B α (R-1-i) ↦ some (b,e))).trans ?_
    rw [Fintype.expect_const]
    rfl

theorem leaf_mean (y : Coins B β) :
    (𝔼 w, payout F (leaf g T sel R r i s b q d y w)) = directTest g T sel F R r i s b q d y := by
  by_cases h : keyed T sel r b q d <;> simp [leaf, directTest, h, payout_none, one_mean]

theorem next_mean (y : Coins B β) :
    (𝔼 w, payout F (next g sel R r i s d y w)) = forward g sel F R r i s d y := by
  unfold next forward
  cases sel d with
  | none => exact Fintype.expect_const _
  | some k => exact one_mean g sel F R r i s k d y

theorem inner_mean (a : Fin B) (j : ℕ) (x y : Coins B β) :
    (𝔼 w, payout F (inner g T sel R r i s d a j x y w)) =
      insideTest g T sel F R r i s a j d x y := by
  by_cases h : down T sel r d = some a
  · simp only [inner, insideTest, h, ↓reduceIte]
    refine (guarded F (attempt g (down T sel r) a 2 d) j
      (fun w : Local B α R i ↦
        (trial (down T sel r) a 2 d x).bind (fun e ↦ next g sel R r i s e y w))).trans ?_
    rw [weight]
    congr 1
    cases trial (down T sel r) a 2 d x with
    | none => exact Fintype.expect_const _
    | some e => exact next_mean g sel F R r i s e y
  simp [inner, insideTest,h,payout_none]

section Closure
variable [Fintype τ] [Nonempty τ] {F : Score B β} {f : Sampler B β τ}

theorem Samples.lift_ok (hf : Samples F f) :
    Samples (returnTo g sel F R s) (lift g sel R s f) := by
  intro a e
  exact (hf.mean _).trans (resume_mean g sel F R s e a)

omit [Fintype α] [Nonempty α] [Nonempty τ] in
theorem Samples.encode_ok (hf : Samples F f) :
    Samples (pay g F) (encoded g f) :=
  fun a e ↦ hf a (encode g e)

theorem Samples.back_ok (hf : Samples F f) :
    Samples (back (read g sel) (pay g F) R s) (encoded g (lift g sel R s f)) := by
  rw [lift_back]
  exact (hf.lift_ok g sel R s).encode_ok g

theorem Samples.retry_ok (hf : Samples F f) :
    (𝔼 w, bit (realize f (retry g sel R s b d) w)) = restart g sel F R s b d :=
  (hf.mean _).trans (retry_mean g sel F R s b d)

theorem Samples.after_ok (hf : Samples F f) (a : Fin B) :
    (𝔼 w, bit (realize (lift g sel R s f) (retry g (down T sel r) R 2 a d) w)) =
      after g T sel F R r s a d :=
  (hf.lift_ok g sel R s).retry_ok g (down T sel r) R 2 a d

theorem Samples.stage_ok (hf : Samples F f) (y : Coins B β) :
    (𝔼 w, bit (realize f (one g sel R r i s b d y) w)) = stage g sel F R r i s b d y :=
  (hf.mean _).trans (one_mean g sel F R r i s b d y)

theorem Samples.direct_ok (hf : Samples F f) (y : Coins B β) :
    (𝔼 w, bit (realize f (leaf g T sel R r i s b q d y) w)) =
      directTest g T sel F R r i s b q d y :=
  (hf.mean _).trans (leaf_mean g T sel F R r i s b q d y)

theorem Samples.inside_ok (hf : Samples F f) (a : Fin B) (j : ℕ) (x y : Coins B β) :
    (𝔼 w, bit (realize f (inner g T sel R r i s d a j x y) w)) =
      insideTest g T sel F R r i s a j d x y :=
  (hf.mean _).trans (inner_mean g T sel F R r i s d a j x y)

theorem Samples.direct_slot (hf : Samples F f) :
    directSlot g T sel F R r b q d i =
      (𝔼 w, bit (directDraw g T sel R r i (low r) b q d f w)) -
      (𝔼 w, bit (directDraw g T sel R r i (high r) b q d f w)) := by
  have eqn (t : Rule) :
      (𝔼 w, bit (directDraw g T sel R r i t b q d f w)) =
      (𝔼 y : Coins B α, directTest g T sel F R r i t b q d (g ∘ y)) := by
    rw [prod_mean]
    exact expect_congr rfl fun y _ ↦ hf.direct_ok g T sel R r i t b q d (g ∘ y)
  simp only [directSlot, expect_sub_distrib, eqn]

theorem Samples.inside_slot (hf : Samples F f) (a : Fin B) (j : ℕ) :
    insideSlot g T sel F R r a d j i =
      (𝔼 w, bit (insideDraw g T sel R r i (low r) d a j f w)) -
      (𝔼 w, bit (insideDraw g T sel R r i (high r) d a j f w)) := by
  have eqn (t : Rule) :
      (𝔼 w, bit (insideDraw g T sel R r i t d a j f w)) =
      (𝔼 x : Coins B α, 𝔼 y : Coins B α, insideTest g T sel F R r i t a j d (g ∘ x) (g ∘ y)) := by
    rw [prod_mean]
    refine expect_congr rfl fun u _ ↦ ?_
    rw [prod_mean]
    exact expect_congr rfl fun y _ ↦ hf.inside_ok g T sel R r i t d a j (g ∘ u) (g ∘ y)
  simp only [insideSlot, expect_sub_distrib, eqn]

end Closure

section Fixed

def pieces (m n : ℕ) : (Fin (m+n) → A) ≃ (Fin m → A) × (Fin n → A) where
  toFun w := (w ∘ Fin.castAdd n, w ∘ Fin.natAdd m)
  invFun t := Fin.append t.1 t.2
  left_inv w := by
    refine funext (Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_)) <;> simp
  right_inv t := by simp [Function.comp_def]

def firstRows {m n : ℕ} (h : m ≤ n) (w : Fin n → A) : Fin m → A :=
  w ∘ Fin.castLE h

theorem firstRows_mean [Fintype A] [Nonempty A] {m n : ℕ} (h : m ≤ n)
    (f : (Fin m → A) → ℝ) :
    (𝔼 w : Fin n → A, f (firstRows h w)) = 𝔼 v, f v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    _ = 𝔼 t : (Fin m → A) × (Fin k → A), f t.1 :=
      Fintype.expect_equiv (pieces m k) _ _ (fun _ ↦ rfl)
    _ = _ := by rw [prod_mean]; simp

def cut {m n k : ℕ} (h : m+n=k) (w : Fin k → A) : (Fin m → A) × (Fin n → A) :=
  pieces m n (w ∘ Fin.cast h)

theorem cut_mean [Fintype A] {m n k : ℕ} (h : m+n=k)
    (f : (Fin m → A) × (Fin n → A) → ℝ) :
    (𝔼 w : Fin k → A, f (cut h w)) = 𝔼 v, f v := by
  subst k
  exact Fintype.expect_equiv (pieces m n) _ _ (fun _ ↦ rfl)

abbrev Fixed (B : ℕ) (α : Type) (R : ℕ) := Tapes B α (R-1) × Tapes B α (R-1)

def toLocal {R i : ℕ} (hi : i < R) (w : Fixed B α R) : Local B α R i :=
  cut (show i + (R-1-i) = R-1 by omega) w.2

def toNested {R i j : ℕ} (hi : i < R) (hj : j < R) (w : Fixed B α R) :
    Nested B α R i j :=
  (firstRows (show j ≤ R-1 by omega) w.1, toLocal hi w)

theorem toLocal_mean {R i : ℕ} (hi : i < R)
    (f : Local B α R i → ℝ) :
    (𝔼 w : Fixed B α R, f (toLocal hi w)) = 𝔼 v, f v := by
  rw [prod_mean]
  simp only [toLocal, cut_mean, Fintype.expect_const]

theorem toNested_mean {R i j : ℕ} (hi : i < R) (hj : j < R)
    (f : Nested B α R i j → ℝ) :
    (𝔼 w : Fixed B α R, f (toNested hi hj w)) = 𝔼 v, f v := by
  rw [prod_mean, prod_mean f]
  refine Eq.trans ?_ (firstRows_mean (show j ≤ R-1 by omega)
    (fun x : Tapes B α j ↦ 𝔼 v : Local B α R i, f (x,v)))
  refine expect_congr rfl fun w _ ↦ ?_
  exact cut_mean (show i + (R-1-i) = R-1 by omega)
    (fun y ↦ f (firstRows (show j ≤ R-1 by omega) w,y))

theorem reindex [Fintype X] [Fintype Y] [Fintype τ] (p : X → Y)
    (hp : ∀ f : Y → ℝ, (𝔼 x, f (p x)) = 𝔼 y, f y)
    (f : Y × τ → Bool) :
    (𝔼 w : X × τ, bit (f (p w.1,w.2))) = (𝔼 v, bit (f v)) := by
  rw [prod_mean, prod_mean (fun v ↦ bit (f v))]
  exact hp (fun y ↦ 𝔼 u, bit (f (y,u)))

variable [Fintype τ] [Nonempty τ] {F : Score B β} {f : Sampler B β τ}

theorem Samples.direct_fixed (hf : Samples F f) (y : Coins B β) (hi : i < R) :
    (𝔼 w : Fixed B α R × τ,
      bit (realize f (leaf g T sel R r i s b q d y) (toLocal hi w.1,w.2))) =
      directTest g T sel F R r i s b q d y :=
  (reindex _ (toLocal_mean hi) _).trans (hf.direct_ok g T sel R r i s b q d y)

theorem Samples.inside_fixed (hf : Samples F f) (a : Fin B) (j : ℕ) (x y : Coins B β)
    (hi : i < R) (hj : j < R) :
    (𝔼 w : Fixed B α R × τ,
      bit (realize f (inner g T sel R r i s d a j x y) (toNested hi hj w.1,w.2))) =
      insideTest g T sel F R r i s a j d x y :=
  (reindex _ (toNested_mean hi hj) _).trans (hf.inside_ok g T sel R r i s d a j x y)

end Fixed

end BeeKEMVariants.Dynamic.Replay.Trials
