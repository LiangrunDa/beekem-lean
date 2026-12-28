module

public import Proofs.BeeKEM.Security.SelectLevelsStable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

structure Criterion (m q h : Nat) where
  accepts : (Evidence m q h → Prop) → Prop
  yes : ∀ p, (∀ E, p E) → accepts p
  mono : ∀ {p r}, (∀ E, p E → r E) → accepts p → accepts r

namespace Criterion

open Evidence

variable (C : Criterion m q h) {M N : Profile m q} {i j : Slot q} {d : Nat}

def Fits (M : Profile m q) : Prop :=
  (∀ x, M.initial x = true → C.accepts (fun E ↦ E.initial x = true)) ∧
  ∀ j, C.accepts (fun E ↦ E.Allows j M (M.keep j))

noncomputable def start (x : User m) : Bool := by
  classical
  exact decide (C.accepts (fun E ↦ E.initial x = true))

theorem start_iff (x : User m) :
    C.start x = true ↔ C.accepts (fun E ↦ E.initial x = true) := by
  classical
  simp only [start,decide_eq_true_eq]

noncomputable def choices (i : Slot q) (M : Profile m q) : Finset Nat := by
  classical
  exact (Finset.range (h+1)).filter fun d ↦ C.accepts (fun E ↦ E.Allows i M d)

theorem mem_choices : d ∈ C.choices i M ↔ d ≤ h ∧ C.accepts (fun E ↦ E.Allows i M d) := by
  classical
  simp only [choices, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem some_choice (i : Slot q) (M : Profile m q) : (C.choices i M).Nonempty :=
  ⟨0, (C.mem_choices).mpr ⟨Nat.zero_le _, C.yes _ fun _ ↦
    ⟨fun p ↦ (Nat.lt_irrefl _ p).elim,fun _ _ _ p ↦ (Nat.not_lt_zero _ p).elim⟩⟩⟩

noncomputable def height (i : Slot q) (M : Profile m q) : Nat :=
  (C.choices i M).max' (C.some_choice i M)

theorem height_spec (i : Slot q) (M : Profile m q) :
    C.height i M ≤ h ∧ C.accepts (fun E ↦ E.Allows i M (C.height i M)) :=
  (C.mem_choices).mp (Finset.max'_mem _ (C.some_choice i M))

theorem le_height (le : d ≤ h) (yes : C.accepts (fun E ↦ E.Allows i M d)) :
    d ≤ C.height i M :=
  Finset.le_max' _ _ ((C.mem_choices).mpr ⟨le,yes⟩)

noncomputable def put (i : Slot q) (M : Profile m q) : Profile m q :=
  {M with keep := Function.update M.keep i (C.height i M)}

noncomputable def scan : Nat → Profile m q
  | 0 => ⟨C.start,fun _ ↦ 0⟩
  | n+1 => if lt : n < q+1 then C.put ⟨n,lt⟩ (scan n) else scan n

structure Invariant (n : Nat) (M : Profile m q) : Prop where
  init : M.initial = C.start
  fits : ∀ j : Slot q, j.val < n → M.keep j ≤ h ∧
    C.accepts (fun E ↦ E.Allows j M (M.keep j))
  best : ∀ N, C.Fits N → Stronger h n M N

variable {C}

theorem Invariant.next (ok : C.Invariant i.val M) :
    C.Invariant (i.val+1) (C.put i M) := by
  have keep : (C.put i M).keep i = C.height i M := Function.update_self ..
  have old (j : Slot q) (lt : j.val < i.val) : (C.put i M).keep j = M.keep j :=
    Function.update_of_ne (Fin.ne_of_val_ne lt.ne) _ _
  have strong : Stronger h i.val (C.put i M) M :=
    ⟨fun _ ↦ id,fun j lt ↦ (min_le_left _ _).trans_eq (old j lt).symm⟩
  refine ⟨ok.init,?_,?_⟩
  · intro j le
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp le) with lt|eq
    · rw [old j lt]
      obtain ⟨cap,yes⟩ := ok.fits j lt
      exact ⟨cap,C.mono (fun E hE ↦ hE.mono le_rfl strong lt.le) yes⟩
    obtain rfl := Fin.ext eq
    rw [keep]
    obtain ⟨cap,yes⟩ := C.height_spec _ M
    exact ⟨cap,C.mono (fun E hE ↦ hE.mono le_rfl strong le_rfl) yes⟩
  intro N valid
  have prev := ok.best N valid
  refine ⟨prev.1,?_⟩
  intro j le
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp le) with lt|eq
  · rw [old j lt]
    exact prev.2 _ lt
  obtain rfl := Fin.ext eq
  rw [keep]
  exact C.le_height (min_le_right _ _)
    (C.mono (fun E hE ↦ hE.mono (min_le_left _ _) prev le_rfl) (valid.2 _))

variable (C)

theorem invariant (le : n ≤ q+1) : C.Invariant n (C.scan n) := by
  induction n with
  | zero =>
    refine ⟨rfl,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim,fun _ ok ↦ ⟨?_,?_⟩⟩
    · exact fun x hit ↦ (C.start_iff x).mpr (ok.1 x hit)
    exact fun _ lt ↦ (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    have lt : n < q+1 := le
    rw [scan,dite_eq_left lt]
    exact Invariant.next (i := ⟨n,lt⟩) (ih lt.le)

noncomputable def greedy : Profile m q := C.scan (q+1)

theorem greedy_fits : C.Fits C.greedy := by
  have ok := C.invariant (n := q+1) le_rfl
  refine ⟨fun x hit ↦ (C.start_iff x).mp ?_, fun j ↦ (ok.fits j j.isLt).2⟩
  rw [← ok.init]
  exact hit

theorem le_greedy (valid : C.Fits M) (i : Slot q) :
    min (M.keep i) h ≤ C.greedy.keep i :=
  ((C.invariant le_rfl).best M valid).2 _ i.isLt

theorem reaches_iff (i : Slot q) :
    h ≤ C.greedy.keep i ↔ ∃ M, h ≤ M.keep i ∧ C.Fits M := by
  refine ⟨fun hit ↦ ⟨_,hit,C.greedy_fits⟩,?_⟩
  rintro ⟨M,deep,valid⟩
  simpa only [min_eq_right deep] using C.le_greedy valid i

end Criterion

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
