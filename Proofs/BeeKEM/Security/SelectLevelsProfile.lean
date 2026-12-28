module

public import Proofs.BeeKEM.Security.SelectLevels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open IdealSecret SingleChallenge

variable {m q h n k d l : Nat} {i j : Slot q} {c : Address m q h} {M N : Profile m q}

structure Evidence (m q h : Nat) where
  initial : User m → Bool
  row : Slot q → Bool
  inputs : Slot q → List (List (Finset (Address m q h)))

namespace Evidence

variable {E : Evidence m q h}

def earlier (i : Slot q) : Address m q h → Bool
  | .inr (.inr (j,_)) => decide (j < i)
  | _ => true

theorem earlier_iff : earlier i c = true ↔ old i c := by
  rcases c with _ | _ | ⟨_,_⟩ <;> simp [earlier,old]

def available (M : Profile m q) (i : Slot q) (s : Finset (Address m q h)) : Bool :=
  (List.ofFn (code m q h).symm).any fun a ↦ decide (a ∈ s) && (earlier i a && M.mark a)

theorem available_iff {s : Finset (Address m q h)} :
    available M i s = true ↔ ∃ a ∈ s, old i a ∧ M.mark a = true := by
  simp only [available,List.any_eq_true,Bool.and_eq_true,earlier_iff,decide_eq_true_eq]
  exact ⟨fun ⟨a,_,yes⟩ ↦ ⟨a,yes⟩,fun ⟨a,yes⟩ ↦
    ⟨a,List.mem_ofFn.mpr ⟨code m q h a,Equiv.symm_apply_apply _ _⟩,yes⟩⟩

def Allows (E : Evidence m q h) (i : Slot q) (M : Profile m q) (d : Nat) : Prop :=
  (0 < d → E.row i = true) ∧
    ∀ l ps, (E.inputs i)[l]? = some ps → l+1 < d →
      ∀ s ∈ ps, ∃ a ∈ s, old i a ∧ M.mark a = true

def allows (E : Evidence m q h) (i : Slot q) (M : Profile m q) (d : Nat) : Bool :=
  (decide (d = 0) || E.row i) &&
    (List.range (d-1)).all fun l ↦ ((E.inputs i)[l]?.getD []).all (available M i)

theorem allows_iff : E.allows i M d = true ↔ E.Allows i M d := by
  simp only [allows,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,available_iff,Allows]
  refine and_congr ?_ ?_
  · exact ⟨fun h pos ↦ h.resolve_left pos.ne',fun h ↦ or_iff_not_imp_left.mpr
      (fun ne ↦ h (Nat.pos_of_ne_zero ne))⟩
  constructor
  · intro ok l ps found lt
    have h := ok l (by omega)
    rw [found,Option.getD_some] at h
    exact h
  intro ok l lt
  cases found : (E.inputs i)[l]? with
  | none => simp
  | some ps => exact ok l ps found (by omega)

def Valid (E : Evidence m q h) (M : Profile m q) : Prop :=
  (∀ x, M.initial x = true → E.initial x = true) ∧
    ∀ i, E.Allows i M (M.keep i)

def Stronger (h n : Nat) (M N : Profile m q) : Prop :=
  (∀ x, N.initial x = true → M.initial x = true) ∧
    ∀ j : Slot q, j.val < n → min (N.keep j) h ≤ M.keep j

theorem Stronger.mark (strong : Stronger h n M N) (le : i.val ≤ n)
    (past : old i c) (hit : N.mark c = true) : M.mark c = true := by
  rcases c with x | _ | ⟨j,l⟩
  · exact strong.1 x hit
  · rfl
  have lt : l.val < N.keep j := of_decide_eq_true hit
  have before : j.val < n := (show j.val < i.val from past).trans_le le
  exact decide_eq_true ((lt_min lt l.isLt).trans_le (strong.2 j before))

theorem Allows.mono (ok : E.Allows i N d) (smaller : l ≤ d)
    (strong : Stronger h n M N) (le : i.val ≤ n) : E.Allows i M l := by
  refine ⟨fun pos ↦ ok.1 (pos.trans_le smaller),?_⟩
  intro j ps found lt s mem
  obtain ⟨a,ha,past,selected⟩ := ok.2 _ _ found (lt.trans_le smaller) _ mem
  exact ⟨a,ha,past,strong.mark le past selected⟩

def options (E : Evidence m q h) (i : Slot q) (M : Profile m q) : Finset Nat :=
  (Finset.range (h+1)).filter (fun d ↦ E.allows i M d = true)

theorem mem_options : d ∈ E.options i M ↔ d ≤ h ∧ E.Allows i M d := by
  simp only [options,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,allows_iff]

theorem some_option (E : Evidence m q h) (i : Slot q) (M : Profile m q) :
    (E.options i M).Nonempty :=
  ⟨0,mem_options.mpr ⟨Nat.zero_le _,fun p ↦ (Nat.lt_irrefl _ p).elim,
    fun _ _ _ p ↦ (Nat.not_lt_zero _ p).elim⟩⟩

def limit (E : Evidence m q h) (i : Slot q) (M : Profile m q) : Nat :=
  (E.options i M).max' (E.some_option i M)

theorem limit_ok (E : Evidence m q h) (i : Slot q) (M : Profile m q) :
    E.limit i M ≤ h ∧ E.Allows i M (E.limit i M) :=
  mem_options.mp (Finset.max'_mem _ (E.some_option i M))

theorem le_limit (ok : E.Allows i M d) (le : d ≤ h) : d ≤ E.limit i M :=
  Finset.le_max' _ _ (mem_options.mpr ⟨le,ok⟩)

end Evidence

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
