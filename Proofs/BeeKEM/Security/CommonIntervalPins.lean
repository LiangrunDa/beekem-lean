module

public import Proofs.BeeKEM.Security.CommonIntervalBand
public import Proofs.BeeKEM.Security.CoveringRow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value Sub)
open CoveringArray (Agrees)

variable {m q k d : Nat} {t : Transcript (User m)} {use : Access m}
  {a : Coord m q} {M N R : Mask m q} {s : Finset (Coord m q)} {v : CoveringArray.Row (Coord m q)}

def mask (v : CoveringArray.Row (Coord m q)) : Mask m q := ⟨fun b ↦ v (.inl b), fun j ↦ v (.inr j)⟩

@[simp] theorem value_mask (v : CoveringArray.Row (Coord m q)) (a : Coord m q) :
    value (mask v) a = v a := by cases a <;> rfl

@[simp] theorem mask_value (M : Mask m q) : mask (value M) = M := rfl

theorem sub_iff : Sub M N ↔ ∀ a, value M a = true → value N a = true :=
  ⟨fun sub ↦ sub.atCoord, fun h ↦ ⟨fun b ↦ h (.inl b), fun j ↦ h (.inr j)⟩⟩

def low (s : Finset (Coord m q)) (v : CoveringArray.Row (Coord m q)) : Mask m q :=
  mask fun a ↦ decide (a ∈ s) && v a

def high (s : Finset (Coord m q)) (v : CoveringArray.Row (Coord m q)) : Mask m q :=
  mask fun a ↦ decide (a ∉ s) || v a

theorem low_iff : value (low s v) a = true ↔ a ∈ s ∧ v a = true := by
  simp only [low, value_mask, Bool.and_eq_true, decide_eq_true_eq]

theorem high_iff : value (high s v) a = true ↔ a ∉ s ∨ v a = true := by
  simp only [high, value_mask, Bool.or_eq_true, decide_eq_true_eq]

theorem ordered (s : Finset (Coord m q)) (v : CoveringArray.Row (Coord m q)) : Sub (low s v) (high s v) :=
  sub_iff.mpr fun _ h ↦ high_iff.mpr (.inr (low_iff.mp h).2)

theorem agrees_iff :
    Agrees s v (value M) ↔ Sub (low s v) M ∧ Sub M (high s v) := by
  constructor
  · intro ok
    refine ⟨sub_iff.mpr ?_, sub_iff.mpr ?_⟩
    · intro c h
      obtain ⟨mem, yes⟩ := low_iff.mp h
      exact (ok c mem).trans yes
    · intro c h
      exact high_iff.mpr (or_iff_not_imp_left.mpr fun mem ↦
        (ok c (not_not.mp mem)).symm.trans h)
  · rintro ⟨lower, upper⟩ c mem
    exact Bool.eq_iff_iff.mpr
      ⟨fun h ↦ (high_iff.mp (upper.atCoord c h)).resolve_left (fun ne ↦ ne mem),
        fun h ↦ lower.atCoord c (low_iff.mpr ⟨mem, h⟩)⟩

def Enough (use : Access m) (k : Nat) (t : Transcript (User m)) (s : Finset (Coord m q))
    (v : CoveringArray.Row (Coord m q)) : Prop :=
  ∀ M, Agrees s v (value M) → ValidMask use k t M

theorem enough_iff : Enough use k t s v ↔
    Sub (least q use t) (low s v) ∧ Sub (high s v) (ceiling k t (low s v)) := by
  rw [← band_iff (ordered s v)]
  simp only [Enough, Band, agrees_iff, and_imp]

theorem Enough.valid (ok : Enough use k t s v) : ValidMask use k t (low s v) :=
  ok _ (agrees_iff.mpr ⟨⟨fun _ h ↦ h, fun _ h ↦ h⟩, ordered s v⟩)

def fixed (k : Nat) (t : Transcript (User m)) (M : Mask m q) : Finset (Coord m q) :=
  Finset.univ.filter fun c ↦ value M c || !(value (ceiling k t M) c)

theorem mem_fixed :
    a ∈ fixed k t M ↔ value M a = true ∨ value (ceiling k t M) a = false := by
  simp only [fixed, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    Bool.not_eq_true']

theorem fixed_enough (ok : ValidMask use k t M) : Enough use k t (fixed k t M) (value M) := by
  intro S agree
  apply ok.between
  · exact sub_iff.mpr fun c yes ↦ (agree c (mem_fixed.mpr (.inl yes))).trans yes
  · apply sub_iff.mpr
    intro c yes
    by_contra ne
    have outside := Bool.eq_false_iff.mpr ne
    have needed := (agree c (mem_fixed.mpr (.inr outside))).symm.trans yes
    exact ne (ok.sub_ceiling.atCoord c needed)

theorem Enough.subset (ok : Enough use k t s v) : fixed k t (low s v) ⊆ s := by
  intro c mem
  rcases mem_fixed.mp mem with yes | forbidden
  · exact (low_iff.mp yes).1
  · by_contra absent
    have mark := (enough_iff.mp ok).2.atCoord c (high_iff.mpr (.inl absent))
    exact Bool.false_ne_true (forbidden.symm.trans mark)

theorem sparse_iff :
    (∃ s : Finset (Coord m q), ∃ v, s.card ≤ d ∧ Enough use k t s v) ↔
      ∃ M : Mask m q, ValidMask use k t M ∧ (fixed k t M).card ≤ d := by
  constructor
  · rintro ⟨s, v, small, ok⟩
    exact ⟨_, ok.valid, (Finset.card_le_card ok.subset).trans small⟩
  · rintro ⟨M, ok, small⟩
    exact ⟨_, _, small, fixed_enough ok⟩

def positions (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :
    Finset (Coord m q) :=
  fixed k t (least q use t)

theorem enough (ok : clear q use k t = true) :
    Enough use k t (positions q use k t) (value (least q use t)) :=
  fixed_enough (exists_valid_iff_least.mp (clear_iff.mp ok))

theorem least_iff : Enough use k t s (value (least q use t)) ↔
    clear q use k t = true ∧ positions q use k t ⊆ s := by
  constructor
  · intro ok
    have eq : low s (value (least q use t)) = least q use t := by
      have same : ∀ a, value (low s (value (least q use t))) a = value (least q use t) a :=
        fun a ↦ Bool.eq_iff_iff.mpr ⟨fun h ↦ (low_iff.mp h).2, (enough_iff.mp ok).1.atCoord a⟩
      exact congrArg mask (funext same)
    exact ⟨clear_iff.mpr ⟨_, ok.valid⟩, by simpa only [positions, eq] using ok.subset⟩
  · rintro ⟨pass, sub⟩ R agree
    exact enough pass R fun a h ↦ agree a (sub h)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
