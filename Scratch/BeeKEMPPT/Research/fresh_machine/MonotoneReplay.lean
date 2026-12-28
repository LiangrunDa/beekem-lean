module

public import Scratch.BeeKEMPPT.Research.fresh_machine.SuffixAdvice

@[expose] public section

namespace BeeKEM.GateFlow

open Finset Real

variable {A : Type} [DecidableEq A]

def trim (h : Finset A → Bool) (kept : Finset A) : List A → Finset A → Finset A
  | [], r => r
  | j::js, r =>
    if j ∉ kept ∧ h (r.erase j) = h r then trim h kept js (r.erase j)
    else trim h kept js r

theorem trim_valid (h : Finset A → Bool) (kept : Finset A) (js : List A) (r : Finset A)
    (hr : kept ⊆ r) :
    kept ⊆ trim h kept js r ∧ trim h kept js r ⊆ r ∧ h (trim h kept js r) = h r := by
  induction js generalizing r with
  | nil => exact ⟨hr,Subset.refl _,rfl⟩
  | cons j js ih =>
    rw [trim]
    split
    · next c =>
        have w : kept ⊆ r.erase j := by
          intro x hx
          exact mem_erase.mpr ⟨fun e ↦ c.1 (e ▸ hx),hr hx⟩
        obtain ⟨u,v,e⟩ := ih (r.erase j) w
        exact ⟨u,v.trans (erase_subset _ _),e.trans c.2⟩
    · exact ih r hr

theorem retained (h : Finset A → Bool) (kept : Finset A) (js : List A) (r : Finset A)
    (hr : kept ⊆ r) (j : A) (listed : j ∈ js) (fresh : j ∉ kept)
    (yes : j ∈ trim h kept js r) :
    ∃ u ⊆ r, kept ⊆ u ∧ j ∈ u ∧ h u = h r ∧ h (u.erase j) ≠ h u := by
  induction js generalizing r with
  | nil => simp at listed
  | cons k ks ih =>
    rw [trim] at yes
    split at yes
    · next c =>
        have w : kept ⊆ r.erase k := by
          intro x hx
          exact mem_erase.mpr ⟨fun e ↦ c.1 (e ▸ hx),hr hx⟩
        have ne := (mem_erase.mp ((trim_valid h kept ks _ w).2.1 yes)).1
        obtain ⟨u,v,p,q,s,e⟩ := ih _ w ((List.mem_cons.mp listed).resolve_left ne) yes
        exact ⟨u,v.trans (erase_subset _ _),p,q,s.trans c.2,e⟩
    · next c =>
        rcases List.mem_cons.mp listed with eq|mem
        · subst k
          exact ⟨r,Subset.refl _,hr,(trim_valid h kept ks r hr).2.1 yes,rfl,
            fun e ↦ c ⟨fresh,e⟩⟩
        · exact ih r hr mem yes

variable (h : ℕ → Finset A → Bool) (r : Finset A) (js : List A)

def recorded : ℕ → Finset A
  | 0 => ∅
  | i+1 => trim (h i) (recorded i) js r

theorem genuine (i : ℕ) : recorded h r js i ⊆ r := by
  induction i with
  | zero => exact empty_subset _
  | succ i ih => exact (trim_valid (h i) _ js r ih).2.1

theorem record_mono : Monotone (recorded h r js) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (trim_valid (h i) _ js r (genuine h r js i)).1

theorem replay_exact (i : ℕ) : h i (recorded h r js (i+1)) = h i r :=
  (trim_valid (h i) _ js r (genuine h r js i)).2.2

theorem new_bit (i : ℕ) (j : A) (listed : j ∈ js)
    (first : j ∉ recorded h r js i) (yes : j ∈ recorded h r js (i+1)) :
    ∃ u ⊆ r, recorded h r js i ⊆ u ∧ j ∈ u ∧
      h i u = h i r ∧ h i (u.erase j) ≠ h i u :=
  retained (h i) _ js _ (genuine h r js i) j listed first yes

theorem missed_before (n : ℕ) :
    ∑ i ∈ range n, (if h i (recorded h r js i) = h i r then 0 else 1 : ℕ) ≤ r.card := by
  have p (i : ℕ) :
      (if h i (recorded h r js i) = h i r then 0 else 1 : ℕ) +
        (recorded h r js i).card ≤ (recorded h r js (i+1)).card := by
    have q : recorded h r js i ⊆ recorded h r js (i+1) :=
      record_mono h r js (Nat.le_succ _)
    split
    · rw [zero_add]; exact card_le_card q
    · next c =>
        have z : recorded h r js i ≠ recorded h r js (i+1) :=
          fun e ↦ c ((congrArg (h i) e).trans (replay_exact h r js i))
        have d := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨q,z⟩)
        omega
  have total (k : ℕ) :
      ∑ i ∈ range k, (if h i (recorded h r js i) = h i r then 0 else 1 : ℕ) ≤
        (recorded h r js k).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_comm]
      exact (add_le_add_right ih _).trans (p k)
  exact (total n).trans (card_le_card (genuine h r js n))

theorem time_exists (n : ℕ) (j : A) :
    ∃ k, j ∈ recorded h r js (k+1) ∨ n ≤ k := ⟨n,Or.inr le_rfl⟩

abbrev TimeMarks (A : Type) (n : ℕ) := A → Fin (n+1)

noncomputable def marks (n : ℕ) : TimeMarks A n :=
  fun j ↦ ⟨Nat.find (time_exists h r js n j), Nat.lt_succ_of_le
    (Nat.find_min' (time_exists h r js n j) (Or.inr le_rfl))⟩

variable [Fintype A]

def beforeMarks {n : ℕ} (v : TimeMarks A n) (i : ℕ) : Finset A :=
  univ.filter fun j ↦ (v j).val < i

theorem marks_exact {n i : ℕ} (hi : i ≤ n) :
    beforeMarks (marks h r js n) i = recorded h r js i := by
  ext j
  simp only [beforeMarks,mem_filter,mem_univ,true_and]
  change Nat.find (time_exists h r js n j) < i ↔ _
  constructor
  · intro d
    have t := Nat.find_spec (time_exists h r js n j)
    exact record_mono h r js d (t.resolve_right (by omega))
  · intro e
    cases i with
    | zero => simp [recorded] at e
    | succ i => exact Nat.lt_succ_of_le (Nat.find_min' _ (Or.inl e))

theorem compressed_replay {n i : ℕ} (hi : i < n) :
    h i (beforeMarks (marks h r js n) (i+1)) = h i r := by
  rw [marks_exact h r js hi]
  exact replay_exact h r js i

theorem stamp_price (n : ℕ) :
    log (Fintype.card (TimeMarks A n)) = Fintype.card A * log ((n:ℝ)+1) := by
  simp only [TimeMarks,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,log_pow]

theorem marked_read (n : ℕ) (S : Potential) (F : ℕ → Potential)
    (R : TimeMarks A n → Potential) (a : ℕ → Path → TimeMarks A n → ℝ) {t ε : ℝ}
    (ht : 0 ≤ t) (score : ∀ i < n, Oriented n i S (F i) ε) (r : Simplex n R)
    (ha : ∀ i < n, ∀ p : Path, p.length = i → ∀ k, a i p k ∈ Set.Icc (-1:ℝ) 1) :
    (n:ℝ)*t*(ε*levelMean S n) ≤ Fintype.card A * log ((n:ℝ)+1) + n*(t^2/2) +
      t*(∑ i ∈ range n, levelMean (remainder n (F i) R (a i)) i) := by
  rw [← stamp_price (A := A)]
  exact advice_read n S F R a ht score r ha

end BeeKEM.GateFlow
