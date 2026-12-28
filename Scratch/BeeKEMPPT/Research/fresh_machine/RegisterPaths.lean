module

public import Scratch.BeeKEMPPT.Research.fresh_machine.PredictRegister

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

noncomputable section

variable {n : ℕ}

def jump (f : Potential) (p : Path) := f p - (f (false::p) + f (true::p))

theorem layer_jump (f : Potential) (i : ℕ) : layer (jump f) i = drop f i := by
  rw [drop,eq_sub_iff_add_eq,layer,← layer_add]
  exact layer_eq _ _ _ fun p _ ↦ sub_add_cancel _ _

theorem split_nonneg (g : Gate n) (p : Path) (hp : p.length < n) : 0 ≤ splitGain g p := by
  rw [splitGain,sub_nonneg]
  unfold entropy
  rw [g.1.split p hp,g.2.split p hp]
  exact superadd (g.1.nn _) (g.2.nn _) (g.1.nn _) (g.2.nn _)

theorem local_toll (L : PairLaw n) (p : Path) (hp : p.length < n) :
    max (splitGain (output L) p - splitGain (input L) p) 0 ≤ jump (forward L) p := by
  have c : splitGain (input L) p + jump (forward L) p =
      splitGain (output L) p + jump (backward L) p := by
    unfold splitGain jump
    linarith [congrFun (chain L) p,congrFun (chain L) (false::p),congrFun (chain L) (true::p)]
  have q : 0 ≤ jump (backward L) p := by
    have a := split_nonneg (L.a,L.c) p hp
    have b := split_nonneg (L.b,L.d) p hp
    unfold splitGain at a b
    unfold jump backward
    linarith
  refine max_le (by linarith) ?_
  have a := split_nonneg (L.a,L.b) p hp
  have b := split_nonneg (L.c,L.d) p hp
  unfold splitGain at a b
  unfold jump forward
  linarith

variable {V E J K : Type} [Fintype E] [DecidableEq E] [Fintype J] [Fintype K] [DecidableEq K]

def requests (sel : J → K) (k : K) : ℝ := ∑ j, if sel j = k then (1:ℝ) else 0

theorem requests_le (sel : J → K) (v h : K → ℝ) (nn : ∀ k, 0 ≤ h k)
    (bound : ∀ k, requests sel k ≤ v k) :
    ∑ j, h (sel j) ≤ ∑ k, v k * h k := by
  calc
    _ = ∑ k, requests sel k * h k := by
      simp only [requests,sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      simp
    _ ≤ _ := sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (bound k) (nn k)

variable (src dst : E → V) (u : E → ℝ) (v : K → ℝ)

theorem local_paths (f : V → ℝ) (h : K → ℝ) (t : J → V) (a : J → Finset E) (sel : J → K)
    (nn : ∀ k, 0 ≤ h k)
    (path : ∀ j, ∃ x, f x ≤ h (sel j) ∧ Trail src dst (a j) x (t j))
    (edge : ∀ e, uses a e ≤ u e) (origin : ∀ k, requests sel k ≤ v k) :
    ∑ j, f (t j) ≤ (∑ k, v k * h k) + ∑ e, u e * max (f (dst e)-f (src e)) 0 := by
  let d := fun e ↦ max (f (dst e)-f (src e)) 0
  have b (j : J) : f (t j) ≤ h (sel j) + ∑ e, (if e ∈ a j then (1:ℝ) else 0) * d e := by
    obtain ⟨x,l,k⟩ := path j
    have p := trail_le src dst f k
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact p.trans (add_le_add_left l _)
  have q := sum_le_sum (s := univ) (fun j _ ↦ b j)
  rw [sum_add_distrib,sum_comm] at q
  refine q.trans (add_le_add (requests_le sel v h nn origin) (sum_le_sum ?_))
  intro e _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (edge e) (le_max_right _ _)

variable (gate : V → Gate n) (L : E → PairLaw n) (R : K → ℕ → Gate n)

def Served (t : J → V) (i : ℕ) (p : Path) :=
  ∃ (a : J → Finset E) (sel : J → K),
    (∀ j, ∃ x, splitGain (gate x) p ≤ splitGain (R (sel j) i) p ∧
      Trail src dst (a j) x (t j)) ∧
    (∀ e, uses a e ≤ u e) ∧ ∀ k, requests sel k ≤ v k

theorem served_layer (t : J → V) (i : ℕ) (hi : i < n)
    (nn : ∀ e, 0 ≤ u e)
    (link : ∀ e, input (L e) = gate (src e) ∧ output (L e) = gate (dst e))
    (path : ∀ p : Path, p.length = i → Served src dst u v gate R t i p) :
    ∑ j, gain (gate (t j)) i ≤
      (∑ k, v k * gain (R k i) i) + ∑ e, u e * drop (forward (L e)) i := by
  have d (p : Path) (hp : p.length = i) :
      ∑ j, splitGain (gate (t j)) p ≤
        (∑ k, v k * splitGain (R k i) p) + ∑ e, u e * jump (forward (L e)) p := by
    obtain ⟨a,sel,q,r,h⟩ := path p hp
    have l := local_paths src dst u v (fun x ↦ splitGain (gate x) p)
      (fun k ↦ splitGain (R k i) p) t a sel (fun k ↦ split_nonneg _ _ (by omega)) q r h
    refine l.trans (add_le_add_right (sum_le_sum ?_) _)
    intro e _
    rw [← (link e).1,← (link e).2]
    exact mul_le_mul_of_nonneg_left (local_toll (L e) p (by omega)) (nn e)
  have h := layer_le _ _ _ d
  rw [layer_add,layer_sum,layer_sum,layer_sum] at h
  simpa only [layer_scale,layer_split,layer_jump] using h

def registerPayment (R : ℕ → Gate n) (err : ℕ → Potential) :=
  entropy (R 0) [] + cost (mistakes err n) (n-mistakes err n)

theorem served_subset (w : Mass n) (root : w.val [] = 1) (t : ℕ → J → V)
    (I : Finset ℕ) (sub : I ⊆ range n)
    (nn : ∀ e, 0 ≤ u e) (vk : ∀ k, 0 ≤ v k)
    (link : ∀ e, input (L e) = gate (src e) ∧ output (L e) = gate (dst e))
    (path : ∀ i ∈ I, ∀ p : Path, p.length = i → Served src dst u v gate R (t i) i p)
    (err : K → ℕ → Potential)
    (fit : ∀ k i, i < n → ∀ p : Path, p.length = i+1 →
      Linked w (R k i) (R k (i+1)) (err k i) p) :
    (∑ i ∈ I, ∑ j, gain (gate (t i j)) i) ≤
      (∑ k, v k * registerPayment (R k) (err k)) + ∑ e, u e * paid (L e) := by
  have a := sum_le_sum (s := I) (fun i hi ↦ served_layer src dst u v gate L R (t i) i
    (mem_range.mp (sub hi)) nn link (path i hi))
  rw [sum_add_distrib,sum_comm (s := I) (t := (univ : Finset K)),
    sum_comm (s := I) (t := (univ : Finset E))] at a
  refine a.trans (add_le_add (sum_le_sum ?_) (sum_le_sum ?_))
  · intro k _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (vk k)
    refine le_trans ?_ (predicted_bound w root (R k) (err k) (fit k))
    exact sum_le_sum_of_subset_of_nonneg sub fun i hi _ ↦ gain_nn _ (mem_range.mp hi)
  · intro e _
    rw [← mul_sum,paid,← sum_drop]
    apply mul_le_mul_of_nonneg_left _ (nn e)
    exact sum_le_sum_of_subset_of_nonneg sub fun i hi _ ↦
      (le_max_right _ _).trans (toll _ (mem_range.mp hi))

theorem register_circuit (w : Mass n) (root : w.val [] = 1) (t : ℕ → J → V)
    (nn : ∀ e, 0 ≤ u e) (vk : ∀ k, 0 ≤ v k)
    (link : ∀ e, input (L e) = gate (src e) ∧ output (L e) = gate (dst e))
    (path : ∀ i < n, ∀ p : Path, p.length = i → Served src dst u v gate R (t i) i p)
    (err : K → ℕ → Potential)
    (fit : ∀ k i, i < n → ∀ p : Path, p.length = i+1 →
      Linked w (R k i) (R k (i+1)) (err k i) p)
    (r : ℕ) (leaf : ∀ p : Path, p.length = n → w.val p ≤ (2:ℝ)^r/2^n)
    {ε : ℝ} (he : 0 ≤ ε) (hs : ∀ i < n, ∀ p : Path, p.length = i →
      Score w (fun j ↦ gate (t i j)) ε p) :
    ((Fintype.card J:ℝ)*ε^2)*((n:ℝ)/2-r*log 2) ≤
      (∑ k, v k * registerPayment (R k) (err k)) + ∑ e, u e * paid (L e) := by
  have a := terminal_bound w r (by simpa [root] using leaf) (fun i j ↦ gate (t i j)) he hs
  rw [root,mul_one] at a
  exact a.trans (served_subset src dst u v gate L R w root t _ (Subset.refl _) nn vk link
    (fun i hi ↦ path i (mem_range.mp hi)) err fit)

theorem fair_value (w : Mass n) {p : Path} (hp : p.length < n)
    (h : w.val (false::p) = w.val p / 2) :
    reserve w p = (1/2) * w.val p := by
  have e : w.val (true::p) = w.val p / 2 := by linarith [w.split p hp]
  have k : cost (1/2) (1/2) = log 2 := by
    rw [attained (by norm_num) (by norm_num),show (1:ℝ)/2+1/2=1 by norm_num,div_one,
      one_div,log_inv]
    ring
  rw [reserve,branch,h,e,show w.val p / 2 = 1/2 * w.val p by ring,cost_scale,k]
  ring

theorem fair_group (w : Mass n) (root : w.val [] = 1) (g : J → Gate n)
    {i : ℕ} (hi : i < n) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ p : Path, p.length = i → Score w g ε p ∧ w.val (false::p) = w.val p / 2) :
    (Fintype.card J:ℝ)*ε^2/2 ≤ ∑ j, gain (g j) i := by
  have h := layer_le _ _ i (fun p hp ↦ score_gain he p (by omega) (hs p hp).1)
  have k : layer (reserve w) i = layer (fun p ↦ 1/2*w.val p) i :=
    layer_eq _ _ i fun p hp ↦ fair_value w (by omega) (hs p hp).2
  rw [layer_scale,k,layer_scale,layer_mass w hi.le,root,mul_one,mul_one_div,layer_sum] at h
  simpa only [layer_split] using h

theorem register_free (w : Mass n) (root : w.val [] = 1) (t : ℕ → J → V)
    (I : Finset ℕ) (sub : I ⊆ range n)
    (nn : ∀ e, 0 ≤ u e) (vk : ∀ k, 0 ≤ v k)
    (link : ∀ e, input (L e) = gate (src e) ∧ output (L e) = gate (dst e))
    (path : ∀ i ∈ I, ∀ p : Path, p.length = i → Served src dst u v gate R (t i) i p)
    (err : K → ℕ → Potential)
    (fit : ∀ k i, i < n → ∀ p : Path, p.length = i+1 →
      Linked w (R k i) (R k (i+1)) (err k i) p)
    {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ i ∈ I, ∀ p : Path, p.length = i →
      Score w (fun j ↦ gate (t i j)) ε p ∧ w.val (false::p) = w.val p / 2) :
    (I.card:ℝ)*((Fintype.card J:ℝ)*ε^2/2) ≤
      (∑ k, v k * registerPayment (R k) (err k)) + ∑ e, u e * paid (L e) := by
  have a := sum_le_sum (s := I) (fun i hi ↦
    fair_group w root (fun j ↦ gate (t i j)) (mem_range.mp (sub hi)) he (hs i hi))
  rw [sum_const,nsmul_eq_mul] at a
  exact a.trans (served_subset src dst u v gate L R w root t _ sub nn vk link path err fit)

end
end BeeKEM.GateFlow
