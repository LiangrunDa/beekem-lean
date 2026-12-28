import Scratch.BeeKEMPPT.HistoryBound

noncomputable section
namespace JointRows.Bee.History

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open Trained (Train Valid loaded view)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

open Finset
open scoped BigOperators

abbrev Tape (n : ℕ) := Fin n → Bool

theorem cylinder {n : ℕ} (D : Finset (Fin n)) (r : Tape n) (f : Tape n → ℝ)
    (nn : ∀ t, 0 ≤ f t) (ok : ∀ t, (∀ i ∈ D, t i = r i) → 1 ≤ f t) :
    (1 : ℝ) / 2 ^ D.card ≤ 𝔼 t, f t := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin n ↦ i ∈ D) (fun _ ↦ Bool)
  let a : ↥D → Bool := (e r).1
  have one (b) : 1 ≤ f (e.symm (a,b)) := by
    apply ok
    intro i hi
    have eq : (e (e.symm (a,b))).1 = (e r).1 := by rw [e.apply_symm_apply]
    exact congrFun eq ⟨i,hi⟩
  rw [Fintype.expect_equiv e f (fun s ↦ f (e.symm s)) (fun _ ↦ by rw [e.symm_apply_apply]),
    Fintype.expect_prod_type]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (single_le_sum (fun i _ ↦ expect_nonneg fun _ _ ↦ nn _) (mem_univ a))
  simpa only [Fintype.expect_const] using
    (expect_le_expect (s := univ) (f := fun _ ↦ (1:ℝ)) (g := fun b ↦ f (e.symm (a,b)))
      (fun b _ ↦ one b))

def extend (s : State) {n : ℕ} (v : Tape n) : State := (s.1,pair s.2 (List.ofFn v))

variable (t : Train) (N : ℕ → ℕ)

def shake : Train := fun a ↦ do
  let h ← t a
  let v ← BitString.sampleList (N a.1)
  return pair h v

theorem shake_fast (ht : Valid t) (hn : ComputableInPolyTime N encUnary encUnary) :
    Valid (shake t N) := by
  unfold Valid at ht ⊢
  realize_ppt [shake]

theorem split (z : ℕ) :
    records p (shake t N) z = (records p t z).bind fun s ↦
      (Cslib.Probability.PMF.uniformOfFintype (Tape (N z))).map (extend s) := by
  simp only [records,loaded,shake,ProbComp.eval_bind,ProbComp.eval_pure,
    BitString.eval_sampleList,BitString.uniformList,PMF.map,PMF.bind_bind,
    Function.comp_def,PMF.pure_bind,extend]

open Classical in
def cost (k : ℕ → ℕ) (u : ListAt) (z : ℕ) (s : State) : ℝ :=
  if Listed k u z s then 1 else 0

theorem cost_le (k : ℕ → ℕ) (u : ListAt) (z : ℕ) (s : State) : cost k u z s ≤ 1 := by
  unfold cost
  split <;> norm_num

theorem cost_nn (k : ℕ → ℕ) (u : ListAt) (z : ℕ) (s : State) : 0 ≤ cost k u z s := by
  unfold cost
  split <;> norm_num

theorem paid (k : ℕ → ℕ) (u : ListAt) (z : ℕ) (μ : PMF State) :
    ((μ.bind fun x ↦ PMF.pure (@decide (Listed k u z x) (Classical.propDecidable _))) true).toReal =
      ∑' x, (μ x).toReal * |cost k u z x| := by
  rw [PMF.bind_apply_toReal_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [abs_of_nonneg (cost_nn _ _ _ _)]
  by_cases h : Listed k u z x <;> simp [cost,h,PMF.pure_apply]

theorem average (k : ℕ → ℕ) (u : ListAt) (z : ℕ) :
    (∑' x, (records p (shake t N) z x).toReal * |cost k u z x|) =
      ∑' s, (records p t z s).toReal * (𝔼 v : Tape (N z), cost k u z (extend s v)) := by
  rw [← paid,split,PMF.bind_bind,PMF.bind_apply_toReal_tsum]
  refine tsum_congr fun s ↦ ?_
  simp only [PMF.bind_map,Function.comp_def,PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.expect_eq_sum_div_card]
  congr 2
  refine sum_congr rfl fun v _ ↦ ?_
  by_cases h : Listed k u z (extend s v) <;> simp [cost,h,PMF.pure_apply]

end JointRows.Bee.History
