import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairLaw

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

def proxy (o : g.Old) (a : (P g.z).PK) : (P g.z).SK :=
  let hits := univ.filter (fun w => (g.pairAt (o w)).1 = a)
  if h : hits.Nonempty then g.secret (o (hits.min' h)) else g.S.fill g.z

theorem proxy_eq (o : g.Old) (a : g.PairSeed)
    (h : ∃ w, (g.pairAt (o w)).1 = (g.pairAt a).1) :
    g.proxy o (g.pairAt a).1 = g.secret a := by
  let hits := univ.filter (fun w => (g.pairAt (o w)).1 = (g.pairAt a).1)
  obtain ⟨w,hw⟩ := h
  have ne : hits.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have ha := (mem_filter.mp (hits.min'_mem ne)).2
  unfold proxy
  dsimp only
  rw [dite_eq_left ne]
  change (g.pairAt (o (hits.min' ne))).2 = (g.pairAt a).2
  unfold pairAt at ha ⊢
  rw [← g.S.pointwise g.z _,← g.S.pointwise g.z _,ha]

structure Scene where
  p : g.Fixed
  o : g.Old
  f : g.Focus
  t : g.CoinTable
  u : g.Fresh
  a : g.PairSeed
  b : g.PairSeed
  k : Bits (bits g.z)

namespace Scene
variable {g} (s : g.Scene)

abbrev pk := (g.pairAt s.a).1
abbrev fk := (g.pairAt s.b).1
abbrev real := (P g.z).share s.pk (g.secret s.b)
abbrev fair := g.randomKey s.k
abbrev OldAt := Fin (g.N g.z)
abbrev Layer := Fin (g.D g.z)
abbrev Slot := Wide.Slot (g.q g.z)

abbrev sub (e : Bool) := if e then g.secret s.a else g.proxy s.o s.pk

abbrev pool (v : OldAt (g := g)) :=
  Function.update (g.pairAt ∘ s.o) v (s.pk,g.S.fill g.z)

abbrev book (v : OldAt (g := g)) (e : Bool) :=
  Fields.arr (fun i => Fields.pairCode g.S g.W g.z
    (((s.pool v) i).1, if i = v then s.sub e else ((s.pool v) i).2))

abbrev focusAt (j : Layer (g := g)) :=
  Fields.publicCode g.W g.z (fun l =>
    (Function.update (g.pairAt ∘ s.f) j (s.fk,g.S.fill g.z) l).1)

abbrev src (j : Layer (g := g)) (v : OldAt (g := g)) :=
  g.prepared s.o s.f s.t j v s.pk s.fk

def cells (j : Layer (g := g)) (v : OldAt (g := g)) : CellGrid (g.D g.z) (g.N g.z) :=
  fun x y l w => g.W.ct g.z
    (exposed (s.src j v) (g.keys s.u) (g.secret (if y then s.p.1 else s.p.2.2.1))
      (g.S.fill g.z) j v (if x then s.real else s.fair) l w)

def out (j : Layer (g := g)) (v : OldAt (g := g)) (i : Slot (g := g))
    (e : Bool) (y : Word) : Bool → Bool → ℝ :=
  response (g.player i) g.z (g.coins s.p) (g.label s.p) (s.book v e)
    (g.root s.p) (s.focusAt j) y (s.cells j v)

def atSlot (j : Layer (g := g)) (v : OldAt (g := g)) (i : Slot (g := g))
    (e : Bool) : ℝ :=
  corner (s.out j v i e (g.actualKey s.p)) - corner (s.out j v i e (g.idealKey s.p))

def across (j : Layer (g := g)) (v : OldAt (g := g)) (i : Slot (g := g)) :=
  s.atSlot j v i true - s.atSlot j v i false

def gap (e : Bool) : ℝ :=
  let H := g.keySide s.p s.o s.f s.t s.u s.pk s.fk (s.sub e)
  H s.real - H s.fair

theorem slot_sum (j : Layer (g := g)) (v : OldAt (g := g)) (e : Bool) :
    let h := g.observation s.p s.o s.f s.t s.u j v s.pk s.fk (s.sub e)
    h s.real - h s.fair = ∑ i, s.atSlot j v i e := by
  intro h
  let q (i : Slot (g := g)) a b :=
    s.out j v i e (g.actualKey s.p) a b - s.out j v i e (g.idealKey s.p) a b
  change ((∑ i, q i true true) - ∑ i, q i true false) -
    ((∑ i, q i false true) - ∑ i, q i false false) = _
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold q atSlot corner
  ring

theorem gap_sum (e : Bool) : s.gap e = ∑ j, ∑ v, ∑ i, s.atSlot j v i e := by
  simp only [gap,keySide,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => sum_congr rfl fun v _ => s.slot_sum j v e

theorem gap_sub :
    s.gap true - s.gap false = ∑ j, ∑ v, ∑ i, s.across j v i := by
  simp only [s.gap_sum,across,sum_sub_distrib]

theorem alone {j : Layer (g := g)} {v : OldAt (g := g)} {i : Slot (g := g)}
    (h : s.across j v i ≠ 0) : ∀ w, (g.pairAt (s.o w)).1 ≠ s.pk := by
  intro w hw
  have eq : s.sub false = s.sub true := g.proxy_eq s.o s.a ⟨w,hw⟩
  apply h
  simp only [across,atSlot,out,book,eq,sub_self]

theorem current (j : Layer (g := g)) (v : OldAt (g := g))
    (ha : ∀ w, (g.pairAt (s.o w)).1 ≠ s.pk) : Isolated (s.cells j v) j v := by
  intro x y l w h
  have hn : number (s.src j v) l w = j.val * g.N g.z + v.val := by
    by_contra hn
    apply h
    simp only [cells,exposed,hn,↓reduceIte]
  obtain ⟨hj,_,hw⟩ := one_address (j := j) (v := v) (s.src j v) hn
  refine ⟨hj,?_⟩
  by_contra ne
  change (Function.update (g.pairAt ∘ s.o) v (s.pk,g.S.fill g.z) w).1 =
    (Function.update (g.pairAt ∘ s.o) v (s.pk,g.S.fill g.z) v).1 at hw
  rw [Function.update_of_ne ne,Function.update_self] at hw
  exact ha w hw

theorem top (j : Layer (g := g)) (v : OldAt (g := g)) :
    LastOnly (s.cells j v) := by
  intro x y l w h
  refine le_antisymm l.isLt (not_lt.mp ?_)
  intro hl
  apply h
  simp only [cells,exposed,birth,hl,↓reduceDIte]

abbrev chosen (v : OldAt (g := g)) (i : Slot (g := g))
    (hd : 0 < g.N g.z → 0 < g.D g.z) (e : Bool) :=
  pickLayer (g.player i) g.z (g.coins s.p) (g.label s.p) (s.book v e) hd

theorem support {j : Layer (g := g)} {v : OldAt (g := g)} {i : Slot (g := g)}
    (hd : 0 < g.N g.z → 0 < g.D g.z) (h : s.across j v i ≠ 0) :
    let c := s.cells j v
    ∃ y, (y = g.actualKey s.p ∨ y = g.idealKey s.p) ∧
      (∃ x b, s.out j v i true y x b ≠ s.out j v i false y x b) ∧
      ∃ e x b w, s.chosen v i hd e v = j ∧ c x b j v ≠ c (!x) b j v ∧
        (s.chosen v i hd e w).val + 1 = g.D g.z ∧
        c x b (s.chosen v i hd e w) w ≠ c x (!b) (s.chosen v i hd e w) w ∧
        (j.val + 1 < g.D g.z → w ≠ v) := by
  intro c
  have hy : ∃ y, (y = g.actualKey s.p ∨ y = g.idealKey s.p) ∧
      corner (s.out j v i true y) ≠ corner (s.out j v i false y) := by
    by_cases hp : corner (s.out j v i true (g.actualKey s.p)) =
        corner (s.out j v i false (g.actualKey s.p))
    · refine ⟨_,Or.inr rfl,fun he => h ?_⟩
      simp only [across,atSlot,hp,he,sub_self]
    exact ⟨_,Or.inl rfl,hp⟩
  obtain ⟨y,hy,hc⟩ := hy
  have he : ∃ e, corner (s.out j v i e y) ≠ 0 := by
    by_contra! he
    exact hc ((he true).trans (he false).symm)
  obtain ⟨e,he⟩ := he
  refine ⟨y,hy,?_,e,?_⟩
  · by_contra! hv
    exact hc (congrArg corner (funext fun x => funext fun b => hv x b))
  exact touches_both (g.player i) g.z (g.coins s.p) (g.label s.p) (s.book v e)
    (g.root s.p) (s.focusAt j) y hd (s.current j v (s.alone h)) (s.top j v) he

theorem selected (v : OldAt (g := g)) (i : Slot (g := g))
    (hd : 0 < g.N g.z → 0 < g.D g.z) :
    ∑ j, |s.across j v i| ≤ 8 := by
  by_cases hm : ∀ j, s.across j v i = 0
  · simp only [hm,abs_zero,sum_const_zero]
    norm_num
  push Not at hm
  obtain ⟨j,hj⟩ := hm
  have bound (e : Bool) : ∑ l, |s.atSlot l v i e| ≤ 4 :=
    piece_sum (g.player i) g.z (g.coins s.p) (g.label s.p) (s.book v e)
      (g.root s.p) (g.actualKey s.p) (g.idealKey s.p) hd v s.focusAt
        (fun l => s.cells l v) (fun l => s.current l v (s.alone hj))
  calc
    _ ≤ ∑ l, (|s.atSlot l v i true| + |s.atSlot l v i false|) :=
      sum_le_sum (fun _ _ => abs_sub _ _)
    _ ≤ 8 := by rw [sum_add_distrib]; linarith [bound true,bound false]

abbrev first (v : OldAt (g := g)) (i : Slot (g := g)) (e : Bool) :=
  (g.player i).plan (g.z,g.coins s.p,g.label s.p,s.book v e)

theorem changed {j : Layer (g := g)} {v : OldAt (g := g)} {i : Slot (g := g)}
    (h : s.across j v i ≠ 0) : s.first v i true ≠ s.first v i false := by
  intro same
  unfold first at same
  have eq (y : Word) : s.out j v i true y = s.out j v i false y := by
    funext x b
    simp only [out,response,view,Projection.score,Fields.left_pair,Fields.right_pair,same]
  apply h
  simp only [across,atSlot,eq,sub_self]

theorem compare_roots {j : Layer (g := g)} {v : OldAt (g := g)} {i : Slot (g := g)}
    (h : s.across j v i ≠ 0) :
    ∃ x b, s.out j v i true (g.actualKey s.p) x b - s.out j v i true (g.idealKey s.p) x b ≠
      s.out j v i false (g.actualKey s.p) x b - s.out j v i false (g.idealKey s.p) x b := by
  by_contra! he
  apply h
  unfold across atSlot corner
  linarith only [he true true,he true false,he false true,he false false]

def affected : ℝ :=
  ∑ v, ∑ i, if s.first v i true = s.first v i false then 0 else 1

theorem cost (hd : 0 < g.N g.z → 0 < g.D g.z) :
    |s.gap true - s.gap false| ≤ 8 * s.affected := by
  rw [s.gap_sub]
  calc
    _ ≤ ∑ j, ∑ v, ∑ i, |s.across j v i| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
      exact abs_sum_le_sum_abs _ _
    _ = ∑ v, ∑ i, ∑ j, |s.across j v i| := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      unfold affected
      simp only [mul_sum]
      refine sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
      split
      · rename_i h
        have zero (j : Layer (g := g)) : s.across j v i = 0 :=
          by_contradiction (fun he => s.changed he h)
        simp [zero]
      rw [mul_one]
      exact s.selected v i hd

end Scene

def publicTotal : ℝ :=
  𝔼 p, 𝔼 d, 𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
    g.signed p d * Scene.gap (g := g) ⟨p,o,f,t,u,a,b,k⟩ false

def privateTotal : ℝ :=
  𝔼 p, 𝔼 d, 𝔼 o, 𝔼 a, 𝔼 f, 𝔼 b, 𝔼 t, 𝔼 u, 𝔼 k,
    let s : g.Scene := ⟨p,o,f,t,u,a,b,k⟩
    g.signed p d * (∑ j, ∑ v, ∑ i, s.across j v i)

theorem split_total : g.keyTotal = g.publicTotal + g.privateTotal := by
  unfold keyTotal publicTotal privateTotal
  iterate 9
    rw [← expect_add_distrib]
    refine expect_congr rfl fun _ _ => ?_
  dsimp only
  rw [← Scene.gap_sub,← mul_add, _root_.add_comm, _root_.sub_add_cancel]
  rfl

theorem pressure_support :
    g.pressure = g.publicTotal + g.privateTotal + g.cipherTotal := by
  rw [g.pressure_coupled,g.split_total]

end Run

#print axioms Run.proxy_eq
#print axioms Run.Scene.alone
#print axioms Run.Scene.support
#print axioms Run.Scene.compare_roots
#print axioms Run.Scene.changed
#print axioms Run.Scene.cost
#print axioms Run.pressure_support

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
