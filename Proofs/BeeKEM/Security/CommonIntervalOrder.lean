module

public import Proofs.BeeKEM.Security.CommonIntervalTouched
public import Mathlib.Order.Antichain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value Sub)

variable {m q k : Nat} {t : Transcript (User m)} {use : Access m}
  {a b c : Coord m q} {M : Mask m q} {x : User m} {i j : Slot q}

def cone (t : Transcript (User m)) : Coord m q → Mask m q
  | .inl u => ⟨fun b ↦ decide (u = b), fun _ ↦ false⟩
  | .inr l => rosterLeast t.dag t.log l

def Needs (t : Transcript (User m)) (a b : Coord m q) : Prop :=
  value (cone t a) b = true

instance (t : Transcript (User m)) (a b : Coord m q) : Decidable (Needs t a b) :=
  inferInstanceAs (Decidable (value (cone t a) b = true))

theorem needs_user : Needs t (Sum.inl x) b ↔ Sum.inl x = b := by
  cases b <;> simp [Needs, cone, value]

theorem needs_initial : Needs t (Sum.inr i) (Sum.inl x) ↔ RosterNeeds t.dag t.log i x :=
  rosterLeast_initial

theorem needs_row : Needs t (Sum.inr i) (Sum.inr j) ↔ RosterDepends t.dag t.log i j :=
  rosterLeast_row

theorem Needs.refl (t : Transcript (User m)) (a : Coord m q) : Needs t a a := by
  cases a with
  | inl => exact needs_user.mpr rfl
  | inr => exact needs_row.mpr .refl

theorem cone_rostered (t : Transcript (User m)) (a : Coord m q) :
    (cone t a).Rostered t.dag t.log := by
  cases a with
  | inl => intro _ impossible; contradiction
  | inr => exact rosterLeast_rostered _ _ _

theorem Needs.forces (dep : Needs t a b) (closed : M.Rostered t.dag t.log)
    (marked : value M a = true) : value M b = true := by
  cases a with
  | inl =>
    obtain rfl := needs_user.mp dep
    exact marked
  | inr i =>
    have sub : Sub (rosterLeast t.dag t.log i) M := rosterLeast_subset closed marked
    exact sub.atCoord b dep

theorem needs_iff : Needs t a b ↔
    ∀ M : Mask m q, M.Rostered t.dag t.log → value M a = true → value M b = true :=
  ⟨fun dep _ ↦ dep.forces, fun h ↦ h _ (cone_rostered _ a) (Needs.refl t a)⟩

theorem Needs.trans (left : Needs t a b) (right : Needs t b c) : Needs t a c :=
  right.forces (cone_rostered _ a) left

theorem Needs.antisymm (left : Needs t a b) (right : Needs t b a) : a = b := by
  cases a with
  | inl => exact needs_user.mp left
  | inr =>
    cases b with
    | inl => exact (needs_user.mp right).symm
    | inr =>
      exact congrArg Sum.inr
        (le_antisymm (needs_row.mp right).depends.le (needs_row.mp left).depends.le)

theorem Needs.past (dep : Needs t (Sum.inr i) (Sum.inr j)) (ne : i ≠ j) :
    j.val+1 ∈ t.dag.past (i.val+1) := by
  apply (Finset.mem_insert.mp (needs_row.mp dep).in_view).resolve_left
  exact fun eq ↦ ne (Fin.ext (Nat.succ.inj eq.symm))

theorem rostered_iff : M.Rostered t.dag t.log ↔
    ∀ a b, Needs t a b → value M a = true → value M b = true := by
  refine ⟨fun closed _ _ dep ↦ dep.forces closed, ?_⟩
  intro h l mark
  exact ⟨fun b need ↦ h (.inr l) (.inl b) (needs_initial.mpr ⟨l, .refl, need⟩) mark,
    fun i edge ↦ h (.inr l) (.inr i) (needs_row.mpr (.single edge)) mark⟩

def optional (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    Finset (Coord m q) :=
  Finset.univ.filter fun a ↦ !(value (least q use t) a) && value (greatest q k t) a

theorem mem_optional : a ∈ optional q use k t ↔
    value (least q use t) a = false ∧ value (greatest q k t) a = true := by
  simp only [optional, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    Bool.not_eq_true']

theorem optional_iff (pass : clear q use k t = true) :
    a ∈ optional q use k t ↔
      ∀ b : Bool, ∃ M : Mask m q, ValidMask use k t M ∧ value M a = b := by
  constructor
  · intro h v
    obtain ⟨no, yes⟩ := mem_optional.mp h
    cases v with
    | false => exact ⟨_, exists_valid_iff_least.mp (clear_iff.mp pass), no⟩
    | true => exact ⟨_, clear_iff_greatest.mp pass, yes⟩
  · intro h
    obtain ⟨_, base, no⟩ := h false
    obtain ⟨_, top, yes⟩ := h true
    exact mem_optional.mpr ⟨Bool.eq_false_iff.mpr fun mark ↦ Bool.false_ne_true
      (no.symm.trans ((valid_iff_range.mp base).1.atCoord a mark)),
      (valid_iff_range.mp top).2.2.atCoord a yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
