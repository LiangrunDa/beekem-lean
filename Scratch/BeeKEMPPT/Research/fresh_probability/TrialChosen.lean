import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairSupport

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Run
open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} {g : Run P bits σ}
namespace Scene
variable (s : g.Scene) (hd : 0 < g.N g.z → 0 < g.D g.z)
  (v : OldAt (g := g)) (i : Slot (g := g))

abbrev index (e : Bool) := s.chosen v i hd e v

def privateRead : ℝ := s.across (s.index hd v i true) v i

def baseline : ℝ := s.atSlot (s.index hd v i false) v i false

def moved : Prop := s.index hd v i true ≠ s.index hd v i false

theorem moved_alone (hm : s.moved hd v i) :
    ∀ w, (g.pairAt (s.o w)).1 ≠ s.pk := by
  intro w hw
  have eq : s.sub false = s.sub true := g.proxy_eq s.o s.a ⟨w,hw⟩
  apply hm
  simp only [index,chosen,book,eq]

theorem off (e : Bool) (ha : ∀ w, (g.pairAt (s.o w)).1 ≠ s.pk)
    (j : Layer (g := g)) (hj : j ≠ s.index hd v i e) : s.atSlot j v i e = 0 :=
  piece_zero (g.player i) g.z (g.coins s.p) (g.label s.p) (s.book v e)
    (g.root s.p) (s.focusAt j) (g.actualKey s.p) (g.idealKey s.p) hd (s.current j v ha) hj

theorem moved_read (hm : s.moved hd v i) :
    s.privateRead hd v i = s.atSlot (s.index hd v i true) v i true := by
  rw [privateRead,across,s.off hd v i false (s.moved_alone hd v i hm) _ hm,sub_zero]

theorem compress :
    (∑ j, s.across j v i) =
      s.privateRead hd v i - if s.moved hd v i then s.baseline hd v i else 0 := by
  by_cases hm : s.moved hd v i
  · have ha := s.moved_alone hd v i hm
    rw [ite_eq_left hm,s.moved_read hd v i hm]
    have each (e : Bool) : (∑ j, s.atSlot j v i e) = s.atSlot (s.index hd v i e) v i e :=
      sum_eq_single_of_mem _ (mem_univ _) (fun j _ h => s.off hd v i e ha j h)
    unfold across baseline
    rw [sum_sub_distrib,each,each]
  rw [ite_eq_right hm,sub_zero,privateRead]
  refine sum_eq_single_of_mem _ (mem_univ _) fun j _ h => ?_
  by_contra he
  have ha := s.alone he
  have hl : s.index hd v i true = s.index hd v i false := not_not.mp hm
  rw [across,s.off hd v i true ha j h,s.off hd v i false ha j (by rwa [← hl]),sub_self] at he
  exact he rfl

theorem moved_contact (hm : s.moved hd v i) (hr : s.privateRead hd v i ≠ 0) :
    let j := s.index hd v i true
    let c := s.cells j v
    let z := s.chosen v i hd true
    ∃ y x m w, (y = g.actualKey s.p ∨ y = g.idealKey s.p) ∧
      corner (s.out j v i true y) ≠ 0 ∧
      c x m j v ≠ c (!x) m j v ∧
      (z w).val + 1 = g.D g.z ∧ c x m (z w) w ≠ c x (!m) (z w) w ∧
      (j.val + 1 < g.D g.z → w ≠ v) := by
  intro j c z
  rw [s.moved_read hd v i hm] at hr
  have hy : ∃ y, (y = g.actualKey s.p ∨ y = g.idealKey s.p) ∧
      corner (s.out j v i true y) ≠ 0 := by
    by_cases hp : corner (s.out j v i true (g.actualKey s.p)) = 0
    · exact ⟨_,Or.inr rfl,fun he => hr (show _ - _ = 0 from sub_eq_zero.mpr (hp.trans he.symm))⟩
    exact ⟨_,Or.inl rfl,hp⟩
  obtain ⟨y,hy,hc⟩ := hy
  obtain ⟨x,m,w,_,hits⟩ :=
    touches_both (g.player i) g.z (g.coins s.p) (g.label s.p) (s.book v true)
      (g.root s.p) (s.focusAt j) y hd (s.current j v (s.moved_alone hd v i hm)) (s.top j v) hc
  exact ⟨y,x,m,w,hy,hc,hits⟩

end Scene

variable (g)

abbrev Common := g.Fixed × g.Sample × g.Old × g.PairSeed × g.Focus × g.CoinTable × g.Fresh

abbrev Site := Fin (g.N g.z) × Wide.Slot (g.q g.z)

abbrev commonScene (c : g.Common) (b : g.PairSeed) (k : Bits (bits g.z)) : g.Scene :=
  ⟨c.1,c.2.2.1,c.2.2.2.2.1,c.2.2.2.2.2.1,c.2.2.2.2.2.2,c.2.2.2.1,b,k⟩

abbrev weight (c : g.Common) := g.signed c.1 c.2.1

abbrev mix (c : g.Common) (x : g.Site) (b : g.PairSeed) (k : Bits (bits g.z)) :=
  g.weight c * (∑ j, (g.commonScene c b k).across j x.1 x.2)

theorem private_mix :
    g.privateTotal = 𝔼 c, ∑ x, 𝔼 b, 𝔼 k, g.mix c x b k := by
  unfold privateTotal
  iterate 5
    conv_rhs => rw [uniform_product]
    refine expect_congr rfl fun _ _ => ?_
  conv_rhs => rw [uniform_product]
  conv_lhs => rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  conv_lhs => rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun _ _ => ?_
  dsimp only [mix,weight,commonScene]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable (hd : 0 < g.N g.z → 0 < g.D g.z)

abbrev switched (c : g.Common) (x : g.Site) : Prop :=
  (g.commonScene c c.2.2.2.1 (fun _ => false)).moved hd x.1 x.2

def baselineMean (c : g.Common) (x : g.Site) : ℝ :=
  𝔼 b, 𝔼 k, g.weight c * (g.commonScene c b k).baseline hd x.1 x.2

def chosenMean (c : g.Common) (x : g.Site) : ℝ :=
  𝔼 b, 𝔼 k, g.weight c * (g.commonScene c b k).privateRead hd x.1 x.2

def chosenTotal : ℝ := 𝔼 c, ∑ x, g.chosenMean hd c x

def baselineEnergy : ℝ := 𝔼 c, ∑ x, (g.baselineMean hd c x)^2

theorem mix_mean (c : g.Common) (x : g.Site) :
    (𝔼 b, 𝔼 k, g.mix c x b k) = g.chosenMean hd c x -
      (if g.switched hd c x then g.baselineMean hd c x else 0) := by
  by_cases h : g.switched hd c x
  · rw [ite_eq_left h,chosenMean,baselineMean]
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun b _ => ?_
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun k _ => ?_
    have hm : (g.commonScene c b k).moved hd x.1 x.2 := h
    rw [mix,Scene.compress _ hd,ite_eq_left hm,mul_sub]
  rw [ite_eq_right h,sub_zero,chosenMean]
  refine expect_congr rfl fun b _ => expect_congr rfl fun k _ => ?_
  have hm : ¬(g.commonScene c b k).moved hd x.1 x.2 := h
  rw [mix,Scene.compress _ hd,ite_eq_right hm,sub_zero]

theorem chosen_identity : g.privateTotal = g.chosenTotal hd -
    𝔼 c, ∑ x, if g.switched hd c x then g.baselineMean hd c x else 0 := by
  rw [g.private_mix,chosenTotal,← expect_sub_distrib]
  refine expect_congr rfl fun c _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => g.mix_mean hd c x

theorem chosen_bound :
    (g.chosenTotal hd - g.privateTotal)^2 ≤
      ((g.N g.z : ℝ) * ((g.q g.z+1 : ℕ) : ℝ)) * g.baselineEnergy hd := by
  rw [g.chosen_identity hd,sub_sub_cancel,baselineEnergy,mul_expect]
  refine (mean_sq _).trans (expect_le_expect fun c _ => ?_)
  let f (x : g.Site) : ℝ := if g.switched hd c x then 1 else 0
  have h := sum_mul_sq_le_sq_mul_sq univ f (g.baselineMean hd c)
  have hb : (∑ x, (f x)^2) ≤ (g.N g.z : ℝ) * ((g.q g.z + 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _ : g.Site, (1:ℝ) := sum_le_sum fun x _ => by unfold f; split <;> norm_num
      _ = _ := by simp [Site,Wide.Slot]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)))
  simp [f]

#print axioms Scene.compress
#print axioms Scene.moved_contact
#print axioms private_mix
#print axioms chosen_identity
#print axioms chosen_bound

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Run
