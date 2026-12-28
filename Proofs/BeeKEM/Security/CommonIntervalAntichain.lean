module

public import Proofs.BeeKEM.Security.CommonIntervalOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value Sub)
open CoveringArray (Agrees)

variable {m q k : Nat} {t : Transcript (User m)} {use : Access m} {s : Finset (Coord m q)}
  {a b : Coord m q} {v : CoveringArray.Row (Coord m q)}

def Independent (use : Access m) (k : Nat) (t : Transcript (User m)) (s : Finset (Coord m q)) :
    Prop :=
  s ⊆ optional q use k t ∧ IsAntichain (Needs t) (s : Set (Coord m q))

def base (use : Access m) (t : Transcript (User m)) (s : Finset (Coord m q)) :
    CoveringArray.Row (Coord m q) :=
  fun b ↦ value (least q use t) b || decide (∃ a ∈ s, a ≠ b ∧ Needs t a b)

theorem base_iff : base use t s b = true ↔
    value (least q use t) b = true ∨ ∃ a ∈ s, a ≠ b ∧ Needs t a b := by
  simp only [base, Bool.or_eq_true, decide_eq_true_eq]

theorem Independent.off (free : Independent use k t s) (mem : b ∈ s) :
    base use t s b = false := by
  apply Bool.eq_false_iff.mpr
  intro mark
  rcases base_iff.mp mark with yes | ⟨a, ha, ne, dep⟩
  · exact Bool.false_ne_true ((mem_optional.mp (free.1 mem)).1.symm.trans yes)
  · exact ne (free.2.eq ha mem dep)

theorem Independent.enough (free : Independent use k t s)
    (pass : clear q use k t = true) : Enough use k t sᶜ (base use t s) := by
  intro R agree
  have includeBase (a : Coord m q) (marked : base use t s a = true) : value R a = true := by
    have out : a ∉ s := fun mem ↦ Bool.false_ne_true ((free.off mem).symm.trans marked)
    exact (agree a (Finset.mem_compl.mpr out)).trans marked
  have source (a : Coord m q) (marked : value R a = true) :
      value (least q use t) a = true ∨ ∃ c ∈ s, Needs t c a := by
    by_cases mem : a ∈ s
    · exact .inr ⟨a, mem, Needs.refl ..⟩
    have inBase := (agree a (Finset.mem_compl.mpr mem)).symm.trans marked
    rcases base_iff.mp inBase with yes | ⟨c, hc, _, dep⟩
    · exact .inl yes
    · exact .inr ⟨c, hc, dep⟩
  apply valid_iff_range.mpr
  refine ⟨sub_iff.mpr (fun a h ↦ includeBase a (base_iff.mpr (.inl h))), ?_, ?_⟩
  · apply rostered_iff.mpr
    intro a b dep marked
    by_cases eq : a = b
    · exact eq ▸ marked
    apply includeBase b
    apply base_iff.mpr
    rcases source a marked with yes | ⟨c, hc, earlier⟩
    · exact .inl (dep.forces (least_rostered _ _ _) yes)
    · refine .inr ⟨c, hc, ?_, earlier.trans dep⟩
      rintro rfl
      exact eq (dep.antisymm earlier)
  · apply sub_iff.mpr
    intro a marked
    rcases source a marked with yes | ⟨c, hc, dep⟩
    · exact (clear_iff_range.mp pass).atCoord a yes
    · exact dep.forces (greatest_rostered _ _ _) (mem_optional.mp (free.1 hc)).2

theorem Enough.independent (ok : Enough use k t sᶜ v) : Independent use k t s := by
  constructor
  · intro a mem
    have out := Finset.notMem_compl.mpr mem
    have left := (enough_iff.mp ok).1
    have right := (enough_iff.mp ok).2
    exact mem_optional.mpr ⟨Bool.eq_false_iff.mpr fun h ↦ out (low_iff.mp (left.atCoord a h)).1,
      (ceiling_sub _ _ _).atCoord a (right.atCoord a (high_iff.mpr (.inl out)))⟩
  · intro a ha b hb ne dep
    let one : Coord m q → Bool := fun c ↦ if c ∈ s then decide (c = a) else v c
    have good : ValidMask use k t (mask one) := by
      apply ok
      intro c mem
      rw [value_mask, show one c = v c from ite_eq_right (Finset.mem_compl.mp mem)]
    have yes : value (mask one) a = true := by
      simp [one, show a ∈ s from ha]
    have no : value (mask one) b = false := by
      simp [one, show b ∈ s from hb, Ne.symm ne]
    exact Bool.false_ne_true (no.symm.trans (Needs.forces dep good.2.1 yes))

theorem independent_iff :
    (∃ v, Enough use k t sᶜ v) ↔ clear q use k t = true ∧ Independent use k t s :=
  ⟨fun ⟨_, ok⟩ ↦ ⟨clear_iff.mpr ⟨_, ok.valid⟩, ok.independent⟩,
    fun ⟨pass, free⟩ ↦ ⟨_, free.enough pass⟩⟩

theorem least_independent (pass : clear q use k t = true) :
    Independent use k t (positions q use k t)ᶜ := by
  apply Enough.independent (v := value (least q use t))
  rw [compl_compl]
  exact enough pass

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
