module

public import Proofs.BeeKEM.Security.SelectLevelsProfile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open IdealSecret SingleChallenge

variable {m q h n k d l : Nat} {i j : Slot q} {c : Address m q h} {M N : Profile m q}

namespace Evidence

variable {E : Evidence m q h}

def put (E : Evidence m q h) (i : Slot q) (M : Profile m q) : Profile m q :=
  {M with keep := Function.update M.keep i (E.limit i M)}

def fill (E : Evidence m q h) : Nat → Profile m q
  | 0 => ⟨E.initial,fun _ ↦ 0⟩
  | n+1 =>
    if lt : n < q+1 then E.put ⟨n,lt⟩ (E.fill n)
    else E.fill n

def optimal (E : Evidence m q h) : Profile m q := E.fill (q+1)

structure Partial (E : Evidence m q h) (n : Nat) (M : Profile m q) : Prop where
  init : M.initial = E.initial
  fits : ∀ i : Slot q, i.val < n → M.keep i ≤ h ∧ E.Allows i M (M.keep i)
  best : ∀ N, E.Valid N → Stronger h n M N

theorem put_old (E : Evidence m q h) (i : Slot q) (M : Profile m q) :
    Stronger h i.val (E.put i M) M := by
  refine ⟨fun _ ↦ id,?_⟩
  intro j lt
  simp only [put,Function.update_of_ne (show j ≠ i from Fin.ne_of_val_ne lt.ne)]
  exact min_le_left _ _

theorem Partial.put (hM : E.Partial i.val M) :
    E.Partial (i.val+1) (E.put i M) := by
  have keep : (E.put i M).keep i = E.limit i M := Function.update_self ..
  have old (j : Slot q) (lt : j.val < i.val) : (E.put i M).keep j = M.keep j :=
    Function.update_of_ne (Fin.ne_of_val_ne lt.ne) _ _
  refine ⟨hM.init,?_,?_⟩
  · intro j le
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp le) with lt | eq
    · rw [old j lt]
      obtain ⟨small,ok⟩ := hM.fits j lt
      exact ⟨small,ok.mono le_rfl (put_old ..) lt.le⟩
    obtain rfl := Fin.ext eq
    rw [keep]
    obtain ⟨small,ok⟩ := E.limit_ok _ M
    exact ⟨small,ok.mono le_rfl (put_old ..) le_rfl⟩
  intro N valid
  have yes := hM.best N valid
  refine ⟨yes.1,?_⟩
  intro j le
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp le) with lt | eq
  · rw [old j lt]
    exact yes.2 _ lt
  obtain rfl := Fin.ext eq
  rw [keep]
  exact le_limit ((valid.2 _).mono (min_le_left _ _) yes le_rfl) (min_le_right _ _)

theorem fill_partial (E : Evidence m q h) (le : n ≤ q+1) : E.Partial n (E.fill n) := by
  induction n with
  | zero =>
    exact ⟨rfl,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim,
      fun _ ok ↦ ⟨ok.1,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩⟩
  | succ n ih =>
    have lt : n < q+1 := le
    rw [fill,dite_eq_left lt]
    exact Partial.put (i := ⟨n,lt⟩) (ih lt.le)

theorem optimal_valid (E : Evidence m q h) : E.Valid E.optimal := by
  have ok := E.fill_partial (n := q+1) le_rfl
  exact ⟨fun _ hit ↦ ok.init ▸ (show (E.fill (q+1)).initial _ = true from hit),
    fun i ↦ (ok.fits i i.isLt).2⟩

theorem optimal_le (E : Evidence m q h) (i : Slot q) : E.optimal.keep i ≤ h :=
  ((E.fill_partial le_rfl).fits i i.isLt).1

theorem Valid.le_optimal (ok : E.Valid M) (i : Slot q) :
    min (M.keep i) h ≤ E.optimal.keep i :=
  ((E.fill_partial le_rfl).best M ok).2 i i.isLt

theorem Valid.mark_optimal (ok : E.Valid M) {a : Address m q h}
    (hit : M.mark a = true) : E.optimal.mark a = true := by
  rcases a with x | _ | ⟨i,l⟩
  · exact ((E.fill_partial le_rfl).best M ok).1 x hit
  · rfl
  have lt : l.val < M.keep i := of_decide_eq_true hit
  exact decide_eq_true ((lt_min lt l.isLt).trans_le (ok.le_optimal i))

def feasible (E : Evidence m q h) (i : Slot q) (d : Nat) : Bool :=
  decide (d < E.optimal.keep i)

theorem feasible_iff (lt : d < h) : E.feasible i d = true ↔
    ∃ M, E.Valid M ∧ d < M.keep i := by
  rw [feasible,decide_eq_true_eq]
  exact ⟨fun hit ↦ ⟨_,E.optimal_valid,hit⟩,
    fun ⟨_,ok,hit⟩ ↦ (lt_min hit lt).trans_le (ok.le_optimal i)⟩

theorem all_iff {goals : Slot q → Nat → Prop}
    (lt : ∀ i d, goals i d → d < h) :
    (∀ i d, goals i d → E.feasible i d = true) ↔
      ∃ M, E.Valid M ∧ ∀ i d, goals i d → d < M.keep i := by
  constructor
  · exact fun ok ↦ ⟨E.optimal,E.optimal_valid,fun i d hit ↦ of_decide_eq_true (ok i d hit)⟩
  rintro ⟨M,ok,all⟩ i d hit
  exact (feasible_iff (lt i d hit)).mpr ⟨M,ok,all i d hit⟩

end Evidence

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
