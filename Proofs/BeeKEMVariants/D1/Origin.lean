module

public import Proofs.BeeKEMVariants.D1.Heap

@[expose] public section

namespace BeeKEMVariants.Dynamic.Heap

inductive Node (α : Type) where
  | leaf (slot : α)
  | fork (slot : α) (left right : Node α)

variable {α : Type} {n : ℕ}

def Node.dep (e : α) : Node α → Prop
  | .leaf a => e = a
  | .fork _ l r => l.dep e ∨ r.dep e

abbrev Layout (α : Type) := ℕ → Node α

def Joins (t : Layout α) (i : ℕ) : Prop :=
  ∃ a, t i = .fork a (t (2*i)) (t (2*i+1))

def Wired (n : ℕ) (t : Layout α) : Prop := ∀ i ∈ parents n, Joins t i

def leaves (n : ℕ) := Finset.Ico n (2*n)

variable {t t' : Layout α} {i j : ℕ} {e : α}

theorem Wired.unpack (ok : Wired n t) (hi : i ∈ parents n) :
    (t i).dep e ↔ (t (2*i)).dep e ∨ (t (2*i+1)).dep e := by
  obtain ⟨a,eq⟩ := ok i hi
  rw [eq, Node.dep]

theorem Wired.down {i : ℕ} (ok : Wired n t) (hi : 0 < i) (h : i < 2*n) (he : (t i).dep e) :
    ∃ v ∈ leaves n, (t v).dep e := by
  by_cases split : i < n
  · have mem : i ∈ parents n := Finset.mem_Ico.mpr ⟨hi,split⟩
    rcases (ok.unpack mem).mp he with l | r
    · exact ok.down (i := 2*i) (by omega) (by omega) l
    · exact ok.down (i := 2*i+1) (by omega) (by omega) r
  exact ⟨i, Finset.mem_Ico.mpr ⟨by omega,h⟩, he⟩
termination_by 2*n - i
decreasing_by all_goals omega

theorem Wired.up {i : ℕ} (ok : Wired n t) (hi : 0 < i) (h : i < 2*n) (he : (t i).dep e) :
    (t 1).dep e := by
  by_cases split : 2 ≤ i
  · have mem : i/2 ∈ parents n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hd : (t (i/2)).dep e := by
      rw [ok.unpack mem]
      rcases (show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega) with l | r
      · exact .inl (l.symm ▸ he)
      · exact .inr (r.symm ▸ he)
    exact ok.up (i := i/2) (by omega) (by omega) hd
  rwa [show i = 1 by omega] at he
termination_by i
decreasing_by omega

theorem Wired.dep_iff (ok : Wired n t) (hn : 0 < n) :
    (t 1).dep e ↔ ∃ v ∈ leaves n, (t v).dep e := by
  refine ⟨ok.down (by decide) (by omega), ?_⟩
  rintro ⟨v,hv,he⟩
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hv
  exact ok.up (hn.trans_le a) b he

def build (n : ℕ) (base : Layout α) (dirty : Finset ℕ) (name : ℕ → α)
    (i : ℕ) : Node α :=
  if _ : 0 < i ∧ i < n ∧ i ∈ dirty then
    .fork (name i) (build n base dirty name (2*i)) (build n base dirty name (2*i+1))
  else base i
termination_by n-i
decreasing_by all_goals omega

variable (nm : ℕ → α) {dirty : Finset ℕ} {base : Layout α}

theorem build_old (stay : i ∉ dirty) : build n base dirty nm i = base i := by
  rw [build]
  simp [stay]

theorem build_leaf (hi : n ≤ i) : build n base dirty nm i = base i := by
  rw [build]
  simp [hi.not_gt]

theorem build_new (hi : i ∈ parents n) (yes : i ∈ dirty) :
    Joins (build n base dirty nm) i := by
  obtain ⟨a,b⟩ := Finset.mem_Ico.mp hi
  refine ⟨nm i, ?_⟩
  rw [build]
  split
  · rfl
  exact False.elim (by simp_all [parents])

theorem wired_of_reuse (old : Wired n t) {m : ℕ}
    (unchanged : ∀ i ∈ parents m, i ∉ dirty → i ∈ parents n ∧ base i = t i ∧
      ∀ j, j = 2*i ∨ j = 2*i+1 → j ∉ dirty ∧ base j = t j) :
    Wired m (build m base dirty nm) := by
  intro i hi
  by_cases change : i ∈ dirty
  · exact build_new nm hi change
  obtain ⟨prev,root,child⟩ := unchanged i hi change
  obtain ⟨l,el⟩ := child (2*i) (.inl rfl)
  obtain ⟨r,er⟩ := child (2*i+1) (.inr rfl)
  unfold Joins
  rw [build_old nm change,build_old nm l,build_old nm r,root,el,er]
  exact old i prev

theorem full_rebuild (n : ℕ) (b : Layout α) :
    Wired n (build n b (parents n) nm) := fun _ hi ↦ build_new nm hi hi

end BeeKEMVariants.Dynamic.Heap
