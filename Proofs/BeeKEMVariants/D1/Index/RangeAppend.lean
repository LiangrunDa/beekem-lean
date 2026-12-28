module

public import Proofs.BeeKEMVariants.D1.Index.RangeSafe

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Program

open Expr Index

variable {s : Index} {p : Bank} {x i : Nat}

theorem logWord_safe (h : Valid p s) :
    logWord.Safe s x (s.n + 1) := by
  simp +instances only [logWord, inc, dec, Safe, Op.guard, eval, Op.run, Lane.view,
    Kind.ty, true_and, and_true, imp_true_iff, decide_eq_true_eq]
  intro ne
  have non : s.n ≠ 0 := fun eq ↦ ne (decide_eq_true eq)
  have hlog := h.logs ((s.n + 1) / 2 - 1) (by omega)
  have := Nat.log2_le_self ((s.n + 1) / 2 - 1 + 1)
  unfold bound
  omega

theorem done_safe (h : Valid p s) : done.Safe s x (s.n + 1) := by
  have head := h.cap
  have count := h.count
  have val : eval s x (.branch (.op .eq .headReg .countReg) logWord (.peek .logs .headReg)) =
      (s.b + 1).log2 := by
    simp +instances only [eval, Op.run, Lane.view, decide_eq_true_eq]
    split
    · rename_i eq
      rw [eq, ← nextLog_eq h.logs]
      simp +instances only [logWord, inc, dec, eval, Lane.view, Op.run, decide_eq_true_eq, nextLog]
    · exact h.logs _ (by omega)
  have le := Nat.log2_le_self (s.b + 1)
  refine ⟨⟨trivial, trivial, ?_⟩, ⟨⟨⟨trivial, trivial, trivial⟩,
    fun _ ↦ logWord_safe h, fun _ ↦ ⟨trivial, Nat.lt_succ_of_le head⟩⟩, trivial, ?_⟩, trivial⟩
  · change s.r + 1 ≤ bound (s.n + 1)
    unfold bound
    omega
  · change eval s x (.branch (.op .eq .headReg .countReg) logWord (.peek .logs .headReg)) +
      1 ≤ bound (s.n + 1)
    rw [val]
    change (s.b + 1).log2 + 1 ≤ 2 * (s.n + 1 + 1)
    omega

theorem maskWord_safe (h : Valid p s) (input : x ≤ s.n) :
    maskWord.Safe s x (s.n + 1) := by
  have count := h.count
  have head := h.cap
  have power := level_iff.mp h.room
  have cut : x - (s.n - s.r) ≤ s.r := by omega
  have low : 2^(x - (s.n - s.r)) ≤ 2^s.r := Nat.pow_le_pow_right (by decide) cut
  have total := mark_small (m := s.masks s.b) cut
  rw [Nat.pow_succ, mark] at total
  simp +instances only [maskWord, origin, dec, Safe, eval, Lane.view, Op.run, Op.guard,
    Kind.ty, true_and, and_true, bound]
  omega

theorem minWord_safe (h : Valid p s) : minWord.Safe s x (s.n + 1) := by
  refine ⟨⟨trivial, trivial, trivial⟩, fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact ⟨⟨trivial, Nat.lt_succ_of_le h.cap⟩, trivial, trivial⟩

theorem needPrev_safe (h : Valid p s) : needPrev.Safe s x (s.n + 1) := by
  have count := h.count
  have head := h.cap
  unfold needPrev both
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, fun _ ↦ trivial⟩
  intro en
  change decide (0 < s.b) = true at en
  have pos := of_decide_eq_true en
  have log := h.logs (s.b - 1) (by omega)
  have := Nat.log2_le_self (s.b - 1 + 1)
  simp +instances only [Safe, eval, Lane.view, Op.run, Op.guard,
    Kind.ty, true_and, and_true, bound]
  omega

theorem prev_safe (h : Valid p s) : append.prev.Safe s x (s.n + 1) := by
  refine ⟨needPrev_safe h, ?_⟩
  intro en
  simp +instances only [append, needPrev, inc, dec, eval_both, eval, Lane.view, Op.run,
    Bool.and_eq_true, decide_eq_true_eq] at en
  have count := h.count
  have head := h.cap
  have pos := en.1
  have log := h.logs (s.b - 1) (by omega)
  rw [log, ← width] at en
  have power := level_iff.mp h.room
  obtain ⟨_, _, up, down⟩ := advance_inputs h.rows pos en.2
  have left := h.starts (s.b - 1) (by omega)
  have mid : s.b - 1 - 2^s.r < s.n + 1 :=
    Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans head))
  have right := h.starts (s.b - 1 - 2^s.r)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega))
  simp +instances only [append, prevWord, inc, dec, Safe, eval, Lane.view, Op.run, Op.guard,
    Kind.ty, true_and, and_true, bound]
  omega

theorem append_safe (h : Valid p s) (input : x ≤ s.n) : append.Safe s x (s.n + 1) := by
  have count := h.count
  have head := h.cap
  constructor
  · exact ⟨trivial, trivial, show s.n + 1 ≤ 2 * (s.n + 1 + 1) by omega⟩
  · exact ⟨done_safe h, fun _ ↦ ⟨trivial, trivial, show s.b + 1 ≤ 2 * (s.n + 1 + 1) by omega⟩,
      fun _ ↦ trivial⟩
  · exact ⟨done_safe h, fun _ ↦ trivial, fun _ ↦
      ⟨trivial, trivial, show s.r + 1 ≤ 2 * (s.n + 1 + 1) by omega⟩⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, Nat.lt_succ_self _, logWord_safe h⟩⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, Nat.lt_succ_self _, trivial⟩⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, Nat.lt_succ_of_le head, ⟨trivial, trivial, trivial⟩⟩⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, Nat.lt_succ_of_le head, maskWord_safe h input⟩⟩
  · exact ⟨trivial, fun _ ↦ ⟨trivial, Nat.lt_succ_of_le head, minWord_safe h⟩⟩
  · exact prev_safe h
  · exact ⟨done_safe h, fun _ ↦ ⟨⟨trivial, trivial, trivial⟩,
      show s.n - s.r < s.n + 1 by omega, minWord_safe h⟩⟩

theorem stored (built : Built s) : Stored s := by
  induction built with
  | init =>
    intro f
    cases f <;> exact ⟨fun _ _ ↦ rfl, fun _ ↦ Nat.zero_le _⟩
  | push old input ih =>
    obtain ⟨_, valid⟩ := old.valid
    exact ih.push old input (append_safe valid input)

end Proofs.BeeKEM.Variants.C1.Range.Program
