module

public import Proofs.BeeKEMVariants.D1.Index.RangeAppend

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

open Expr Index

variable {s : Index} {p : Bank} {t : Nat}

theorem owner_safe (pos : 0 < t) (cap : t ≤ s.n) : ownerWord.Safe s t s.n :=
  ⟨⟨trivial, trivial, trivial⟩, show t - 1 < s.n by omega⟩

theorem bit_safe (h : Valid p s) (pos : 0 < t) (cap : t ≤ s.n) :
    Safe s t s.n (.op .bit (.peek .masks ownerWord)
      (.op .sub (dec .arg) (.peek .starts ownerWord))) := by
  let i := s.owner (t - 1)
  obtain ⟨lo, hi, le, small⟩ := h.location pos cap (i := i) rfl
  have count := h.count
  have start : s.starts i = base i := by
    by_cases eq : i = s.b
    · rw [eq] at lo ⊢
      exact (h.current (by omega)).1
    · exact h.starts _ (by omega)
  rw [base_step] at hi
  have power := level_iff.mp (show t - 1 - s.starts i < width i by omega)
  refine ⟨⟨owner_safe pos cap, small⟩,
    ⟨⟨trivial, trivial, trivial⟩, ⟨owner_safe pos cap, small⟩, trivial⟩, ?_⟩
  change 2^(t - 1 - s.starts i) ≤ 2 * (s.n + 1)
  omega

theorem window_safe {e : Expr .word} (h : Valid p s) (safe : e.Safe s t s.n)
    (lev : level.Safe s t s.n) (i k : Nat) (ie : eval s t e = i) (ke : eval s t level = k)
    (hi : i < s.b) (hk : k < width i) : (window e).Safe s t s.n := by
  have top := h.cap
  have count := h.count
  have lt := slot_lt hi hk
  have a : eval s t e < s.n := by
    rw [ie]
    exact hi.trans_le top
  refine ⟨⟨⟨safe, a⟩, lev, ?_⟩, ?_⟩
  · change s.starts (eval s t e) + eval s t level ≤ 2 * (s.n + 1)
    rw [ie, ke, h.starts _ hi]
    omega
  · change s.starts (eval s t e) + eval s t level < s.n
    rw [ie, ke, h.starts _ hi]
    omega

theorem middle_safe (h : Valid p s) (pos : 0 < t) (cap : t ≤ s.n) :
    middle.Safe s t s.n := by
  let i := s.owner (t - 1)
  let f := s.b - 1
  let k := s.logs (f - i - 2)
  obtain ⟨_, _, _, small⟩ := h.location pos cap (i := i) rfl
  have head := h.cap
  have oi := owner_safe pos cap
  refine ⟨⟨⟨oi, trivial, show i + 1 ≤ 2 * (s.n + 1) by omega⟩,
    ⟨trivial, trivial, trivial⟩, trivial⟩, ?_, fun _ ↦ trivial⟩
  intro en
  have gap : i + 1 < f := of_decide_eq_true en
  have hf : f < s.b := by unfold f at *; omega
  have addr : f - i - 2 < s.n := by omega
  have eq : k = (f - i - 1).log2 := by
    unfold k
    rw [h.logs _ addr, show f - i - 2 + 1 = f - i - 1 by omega]
  obtain ⟨lt, left, right, _, _⟩ := cover gap eq
  have lev : level.Safe s t s.n := by
    exact ⟨⟨⟨⟨trivial, trivial, trivial⟩, oi, trivial⟩,
      ⟨trivial, trivial, show 1 + 1 ≤ 2 * (s.n + 1) by omega⟩, trivial⟩, addr⟩
  have power : 2^k ≤ f - i - 1 := by
    rw [eq]
    exact Nat.log2_self_le (by omega)
  have lhs : (op .add ownerWord (.pow level)).Safe s t s.n :=
    ⟨oi, ⟨lev, show 2^k ≤ 2 * (s.n + 1) by omega⟩,
      show i + 2^k ≤ 2 * (s.n + 1) by omega⟩
  have rhs : (dec (dec .headReg)).Safe s t s.n :=
    ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  exact ⟨trivial, ⟨window_safe h lhs lev _ _ rfl rfl (lt.trans hf) left,
    window_safe h rhs lev _ _ rfl rfl (by change f - 1 < s.b; omega) right, trivial⟩, trivial⟩

theorem pastFull_safe (h : Valid p s) (pos : 0 < t) (cap : t ≤ s.n) :
    pastFull.Safe s t s.n := by
  obtain ⟨_, _, _, small⟩ := h.location pos cap rfl
  have head := h.cap
  refine ⟨⟨⟨owner_safe pos cap, trivial, show s.owner (t - 1) + 1 ≤ 2 * (s.n + 1) by omega⟩,
    trivial, trivial⟩, ?_, fun _ ↦ trivial⟩
  intro _
  apply Safe.both (middle_safe h pos cap)
  exact ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, show s.b - 1 < s.n by omega⟩, trivial⟩

theorem pastEnd_safe (h : Valid p s) : pastEnd.Safe s t s.n := by
  have count := h.count
  have baseLt := base_ge s.b
  refine ⟨⟨trivial, trivial, trivial⟩, fun _ ↦ trivial, ?_⟩
  intro ne
  have nz : s.r ≠ 0 := fun hr ↦ ne (decide_eq_true hr)
  exact ⟨trivial, ⟨trivial, show s.b < s.n by omega⟩, trivial⟩

theorem probe_safe (h : Valid p s) (t : Nat) : probe.Safe s t s.n := by
  refine ⟨⟨trivial, trivial, trivial⟩, fun _ ↦ trivial, fun nz ↦
    ⟨⟨trivial, trivial, trivial⟩, fun _ ↦ trivial, fun inside ↦ ?_⟩⟩
  have pos : 0 < t := Nat.pos_of_ne_zero fun ht ↦ nz (decide_eq_true ht)
  have cap : t ≤ s.n := Nat.le_of_not_lt fun ht ↦ inside (decide_eq_true ht)
  apply Safe.both (bit_safe h pos cap)
  exact ⟨⟨owner_safe pos cap, trivial, trivial⟩, fun _ ↦ trivial,
    fun _ ↦ Safe.both (pastFull_safe h pos cap) (pastEnd_safe h)⟩

end Proofs.BeeKEM.Variants.C1.Range.Program
