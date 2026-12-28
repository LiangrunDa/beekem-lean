module

public import Proofs.BeeKEM.Security.CommonIntervalWidth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value)

variable {m q k : Nat} {t : Transcript (User m)} {use : Access m}
  {s : Finset (Coord m q)} {a b : Coord m q} {M : Mask m q}

def orderNumber : Coord m q → Nat
  | .inl _ => 0
  | .inr i => i.val+1

theorem Needs.strict (dep : Needs t a b) (ne : a ≠ b) : orderNumber b < orderNumber a := by
  cases a with
  | inl => exact (ne (needs_user.mp dep)).elim
  | inr i =>
    cases b with
    | inl => exact Nat.succ_pos _
    | inr j => exact t.dag.ranked (dep.past (fun eq ↦ ne (congrArg Sum.inr eq)))

def ideal (use : Access m) (t : Transcript (User m)) (s : Finset (Coord m q)) : Mask m q :=
  mask fun b ↦ value (least q use t) b || decide (∃ a ∈ s, Needs t a b)

theorem ideal_iff : value (ideal use t s) b = true ↔
    value (least q use t) b = true ∨ ∃ a ∈ s, Needs t a b := by
  simp only [ideal, value_mask, Bool.or_eq_true, decide_eq_true_eq]

theorem ideal_valid (pass : clear q use k t = true) (sub : s ⊆ optional q use k t) :
    ValidMask use k t (ideal use t s) := by
  apply valid_iff_range.mpr
  refine ⟨sub_iff.mpr fun _ h ↦ ideal_iff.mpr (.inl h), ?_, ?_⟩
  · apply rostered_iff.mpr
    intro c d dep yes
    rw [ideal_iff] at yes ⊢
    rcases yes with low | ⟨u, mem, old⟩
    · exact .inl (dep.forces (least_rostered _ _ _) low)
    · exact .inr ⟨u, mem, old.trans dep⟩
  · apply sub_iff.mpr
    intro c yes
    rcases ideal_iff.mp yes with low | ⟨u, mem, old⟩
    · exact (clear_iff_range.mp pass).atCoord c low
    · exact old.forces (greatest_rostered _ _ _) (mem_optional.mp (sub mem)).2

def tips (use : Access m) (k : Nat) (t : Transcript (User m)) (M : Mask m q) :
    Finset (Coord m q) :=
  let live := (optional q use k t).filter fun a ↦ value M a
  live.filter fun a ↦ ∀ b ∈ live, Needs t b a → a = b

theorem mem_tips : a ∈ tips use k t M ↔
    a ∈ optional q use k t ∧ value M a = true ∧
      ∀ b ∈ optional q use k t, value M b = true → Needs t b a → a = b := by
  simp only [tips, Finset.mem_filter, and_assoc, and_imp]

theorem tips_independent (use : Access m) (k : Nat) (t : Transcript (User m)) (M : Mask m q) :
    Independent use k t (tips use k t M) := by
  refine ⟨fun _ h ↦ (mem_tips.mp h).1, ?_⟩
  intro c hc d hd ne dep
  obtain ⟨mem, yes, _⟩ := mem_tips.mp hc
  exact ne ((mem_tips.mp hd).2.2 c mem yes dep).symm

theorem tips_cover (mem : a ∈ optional q use k t) (yes : value M a = true) :
    ∃ b ∈ tips use k t M, Needs t b a := by
  let above := (optional q use k t).filter fun c ↦ value M c = true ∧ Needs t c a
  have nonempty : above.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem, yes, Needs.refl t a⟩⟩
  obtain ⟨b, inSet, high⟩ := Finset.exists_max_image above orderNumber nonempty
  obtain ⟨included, marked, dep⟩ := Finset.mem_filter.mp inSet
  refine ⟨b, mem_tips.mpr ⟨included, marked, ?_⟩, dep⟩
  intro c active used linked
  by_contra ne
  exact (linked.strict (Ne.symm ne)).not_ge
    (high c (Finset.mem_filter.mpr ⟨active, used, linked.trans dep⟩))

theorem ideal_tips (ok : ValidMask use k t M) : ideal use t (tips use k t M) = M := by
  have eq (c : Coord m q) : value (ideal use t (tips use k t M)) c = value M c := by
    rw [Bool.eq_iff_iff, ideal_iff]
    constructor
    · rintro (lower | ⟨u, mem, dep⟩)
      · exact (valid_iff_range.mp ok).1.atCoord c lower
      · exact dep.forces ok.2.1 (mem_tips.mp mem).2.1
    · intro mark
      by_cases low : value (least q use t) c = true
      · exact .inl low
      · exact .inr (tips_cover (mem_optional.mpr ⟨Bool.eq_false_iff.mpr low,
          (valid_iff_range.mp ok).2.2.atCoord c mark⟩) mark)
  exact congrArg mask (funext eq)

theorem tips_ideal (free : Independent use k t s) : tips use k t (ideal use t s) = s := by
  have live (c : Coord m q) (mem : c ∈ optional q use k t)
      (mark : value (ideal use t s) c = true) : ∃ e ∈ s, Needs t e c :=
    (ideal_iff.mp mark).resolve_left fun low ↦ Bool.false_ne_true
      ((mem_optional.mp mem).1.symm.trans low)
  have marked (c : Coord m q) (mem : c ∈ s) : value (ideal use t s) c = true :=
    ideal_iff.mpr (.inr ⟨_, mem, Needs.refl t c⟩)
  ext c
  rw [mem_tips]
  constructor
  · rintro ⟨included, yes, maximal⟩
    obtain ⟨e, he, dep⟩ := live _ included yes
    exact (maximal e (free.1 he) (marked e he) dep).symm ▸ he
  · intro hc
    refine ⟨free.1 hc, marked _ hc, ?_⟩
    intro e included yes dep
    obtain ⟨u, hu, earlier⟩ := live e included yes
    obtain rfl := free.2.eq hu hc (earlier.trans dep)
    exact earlier.antisymm dep

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
