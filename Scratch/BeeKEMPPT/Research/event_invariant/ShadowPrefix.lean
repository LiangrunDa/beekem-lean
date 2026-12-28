import Proofs.BeeKEM.PPT.Frontier.MachinePlayer
import Proofs.BeeKEM.Security.GeneralSelectLatestLog
import Proofs.BeeKEM.Security.Separation
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace BeeKEM.ShadowPrefix

open Proofs.BeeKEM Proofs.BeeKEM.Security
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.PPT.Frontier.Fields
open Live Live.Wide

section Rotation
variable {U : Type} [DecidableEq U] {P : Suite} {v : Proofs.BeeKEM.Sample U P}
    {qs : List (Query U)} {k j e : ℕ} {x u : U} {s : View} {τ : Tape P}

/-- If the old peer comes from the last update in the sending tree and is held,
    every challenged view containing it must go outside that tree on this user's
    rotation chain. No assumption on successful reading of the challenge is used. -/
theorem rotation_gap (log : Archive.PublicLog v v.net.dag qs)
    (safe : BeePred v.net.dag k qs) (live : j ∈ v.seen) (sent : v.ops j = .update u τ)
    (ne : x ≠ u) (last : LastUpdate v.net (v.net.dag.past j) x e)
    (closed : v.net.dag.Closed s) (sub : s ⊆ v.seen)
    (ordered : OrderedRotations v.net.dag qs x)
    (leak : Query.compromise x s ∈ qs) (seen : e ∈ s)
    (kept : e + 1 ∈ (Retention.last k).keep (v.net.issued s x)) :
    ∀ a n d, Query.challenge a n d ∈ qs → e ∈ v.net.dag.atEvent d →
      ∃ f ∈ v.net.dag.atEvent d \ v.net.dag.atEvent j,
        Query.update x f ∈ qs ∧ e ∈ v.net.dag.past f := by
  have records : RecordsRotations v.net qs s := fun i hi ↦ log.records i (sub hi)
  have present := mem_rotations.mpr ⟨seen, (records e seen x).mpr last.2.1⟩
  have bound := log.lastUpdate live sent ne last
  intro a n d asked inside
  obtain ⟨f, up, later, hd⟩ :=
    safe.retained_successor closed ordered asked leak records present kept inside
  exact ⟨f, Finset.mem_sdiff.mpr ⟨hd, fun hj ↦
    (v.net.dag.ranked later).not_ge (bound.2 _ hj up)⟩, up, later⟩

end Rotation

section Prefix
variable {M : ℕ} {H Y S : Type}

abbrev Call (M : ℕ) := Request (User M)

/-- A predicted request must be output before the corresponding reply is supplied. -/
structure Forecast (M : ℕ) (S : Type) where
  move : S → Bool ⊕ Call M
  update : S → Word → S
  finish : S → Machine.Cell

def real (a : Machine.Program) (M : ℕ) : Forecast M Machine.Cell where
  move := Machine.decideAt a M
  update := Machine.next a
  finish := id

variable (issue : H → Call M → H × Y) (render hide : Y → Word)
    (p : Forecast M S)

/-- The terminal host and client states after the indicated list of actual calls. -/
def Walk (issue : H → Call M → H × Y) (view : Y → Word)
    (p : Forecast M S) : List (Call M) → H → S → H → S → Prop
  | [], h, s, k, t => k = h ∧ t = s
  | q :: qs, h, s, k, t =>
    p.move s = .inr q ∧
    Walk issue view p qs (issue h q).1 (p.update s (view (issue h q).2)) k t

def journal (issue : H → Call M → H × Y) : H → List (Call M) → List (Call M × Y)
  | _, [] => []
  | h, q :: qs => (q, (issue h q).2) :: journal issue (issue h q).1 qs

/-- Only the actual replies are replayed. A wrong move ends this candidate's test. -/
def checks (hide : Y → Word) (p : Forecast M S) :
    List (Call M × Y) → S → Machine.Cell → Prop
  | [], s, c => p.finish s = c
  | (q, y) :: tail, s, c =>
    p.move s = .inr q ∧ checks hide p tail (p.update s (hide y)) c

/-- On a real segment, checking a candidate against the actual observations is
    equivalent to a standalone replay with the same commands, host and end cell. -/
theorem checks_iff (a : Machine.Program) (qs : List (Call M)) (h k : H)
    (b c : Machine.Cell) (s : S) (run : Walk issue render (real a M) qs h b k c) :
    checks hide p (journal issue h qs) s c ↔
      ∃ t, Walk issue hide p qs h s k t ∧ p.finish t = c := by
  induction qs generalizing h b s with
  | nil =>
    obtain ⟨rfl, _⟩ := run
    simp [checks, journal, Walk]
  | cons q qs ih =>
    rw [Walk] at run
    simp only [journal, checks, Walk]
    rw [ih _ _ _ run.2]
    exact ⟨fun ⟨m, t, w, f⟩ ↦ ⟨t, ⟨m, w⟩, f⟩,
      fun ⟨t, ⟨m, w⟩, f⟩ ↦ ⟨m, t, w, f⟩⟩

/-- Any future interaction uses precisely the same end cell, including the length
    component of the space bound and the overflow state. -/
theorem resume (a : Machine.Program) (qs : List (Call M)) (h k : H)
    (b c : Machine.Cell) (s : S) (run : Walk issue render (real a M) qs h b k c)
    (ok : checks hide p (journal issue h qs) s c)
    (later : H → Machine.Cell → Bool) :
    ∃ t, Walk issue hide p qs h s k t ∧ later k (p.finish t) = later k c := by
  obtain ⟨t, w, f⟩ := (checks_iff issue render hide p a qs h k b c s run).mp ok
  exact ⟨t, w, congrArg (later k) f⟩

/-- Each block can have its own predictor. The starting cell comes from the
    preceding block, not from any oracle for old client states. -/
structure Block (M : ℕ) (S : Type) where
  calls : List (Call M)
  forecast : Forecast M S
  start : Machine.Cell → S

def Accepted (issue : H → Call M → H × Y) (render hide : Y → Word)
    (a : Machine.Program) :
    List (Block M S) → H → Machine.Cell → H → Machine.Cell → Prop
  | [], h, b, k, c => k = h ∧ c = b
  | f :: fs, h, b, k, c =>
    ∃ h' c', Walk issue render (real a M) f.calls h b h' c' ∧
      checks hide f.forecast (journal issue h f.calls) (f.start b) c' ∧
      Accepted issue render hide a fs h' c' k c

def Replayed (issue : H → Call M → H × Y) (hide : Y → Word) :
    List (Block M S) → H → Machine.Cell → H → Machine.Cell → Prop
  | [], h, b, k, c => k = h ∧ c = b
  | f :: fs, h, b, k, c =>
    ∃ h' t, Walk issue hide f.forecast f.calls h (f.start b) h' t ∧
      Replayed issue hide fs h' (f.forecast.finish t) k c

theorem blocks (a : Machine.Program) (fs : List (Block M S)) (h k : H)
    (b c : Machine.Cell) (ok : Accepted issue render hide a fs h b k c) :
    Replayed issue hide fs h b k c := by
  induction fs generalizing h b with
  | nil => exact ok
  | cons f fs ih =>
    obtain ⟨h', c', run, pass, tail⟩ := ok
    obtain ⟨t, w, eq⟩ := (checks_iff issue render hide f.forecast a
      f.calls h h' b c' (f.start b) run).mp pass
    exact ⟨h', t, w, eq.symm ▸ ih _ _ tail⟩

end Prefix

noncomputable section
open Finset
open scoped BigOperators

/-- Conditional masses of a successful attempt with the two possible scores. -/
structure Law where
  mark : Bool → ℝ
  positive : ∀ b, 0 ≤ mark b
  total : mark true + mark false ≤ 1

def Law.roll (s : Law) (c : ℝ) : ℝ :=
  s.mark true + (1 - (s.mark true + s.mark false)) * c

def Law.value (s : Law) : ℕ → ℝ
  | 0 => 0
  | n + 1 => s.roll (s.value n)

theorem Law.bounds (s : Law) (n : ℕ) : 0 ≤ s.value n ∧ s.value n ≤ 1 := by
  induction n with
  | zero => simp [Law.value]
  | succ n ih =>
    rw [Law.value, Law.roll]
    have hp := sub_nonneg.mpr s.total
    constructor
    · exact add_nonneg (s.positive _) (mul_nonneg hp ih.1)
    · have := mul_le_mul_of_nonneg_left ih.2 hp
      linarith [s.positive false]

def gap (s t : Law) := max |s.mark true - t.mark true| |s.mark false - t.mark false|

theorem retry_bound (s t : Law) (n : ℕ) :
    |s.value n - t.value n| ≤ n * gap s t := by
  induction n with
  | zero => simp [Law.value]
  | succ n ih =>
    have h := t.bounds n
    have first : |s.roll (s.value n) - s.roll (t.value n)| ≤ n * gap s t := by
      rw [Law.roll, Law.roll, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr s.total)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (sub_le_self _ (add_nonneg (s.positive _) (s.positive _)))).trans ih
    have last : |s.roll (t.value n) - t.roll (t.value n)| ≤ gap s t := by
      have eq : s.roll (t.value n) - t.roll (t.value n) =
          (1 - t.value n) * (s.mark true - t.mark true) -
            t.value n * (s.mark false - t.mark false) := by unfold Law.roll; ring
      rw [eq]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2), abs_of_nonneg h.1]
      calc
        _ ≤ (1 - t.value n) * gap s t + t.value n * gap s t :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr h.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h.1)
        _ = gap s t := by ring
    rw [Law.value, Law.value, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ (s.roll (t.value n)) _).trans (add_le_add first last)

variable {R I : Type} [Fintype R] [Nonempty R] [Fintype I]

/-- A replay index can depend on the hidden old input. It need only exist where
    the old-side weight is nonzero. No selector is an argument to a public test. -/
theorem forecast_bound (s t : R → Law) (w : R → ℝ) (hw : ∀ r, |w r| ≤ 1)
    (d : I → Bool → R → ℝ)
    (covered : ∀ r, w r ≠ 0 → ∃ i, ∀ b, (s r).mark b - (t r).mark b = d i b r)
    (n : ℕ) :
    (𝔼 r, w r * ((s r).value n - (t r).value n)) ^ 2 ≤
      (n : ℝ)^2 * ∑ i, ∑ b, 𝔼 r, d i b r ^ 2 := by
  have jensen (f : R → ℝ) : (𝔼 r, f r)^2 ≤ 𝔼 r, (f r)^2 := by
    simpa only [one_mul, one_pow, Fintype.expect_one] using
      expect_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) f
  refine (jensen _).trans ?_
  simp_rw [← expect_sum_comm]
  rw [mul_expect]
  refine expect_le_expect fun r _ ↦ ?_
  by_cases h : w r = 0
  · rw [h, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨i, same⟩ := covered r h
  have bound : |w r * ((s r).value n - (t r).value n)| ≤ n * gap (s r) (t r) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw r)).trans (retry_bound _ _ _)
  have pos : 0 ≤ gap (s r) (t r) := (abs_nonneg _).trans (le_max_left _ _)
  have upper := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) pos)).mpr bound
  rw [sq_abs, mul_pow (n : ℝ) (gap (s r) (t r))] at upper
  refine upper.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  refine le_trans ?_ (single_le_sum (f := fun i ↦ ∑ b, d i b r ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i))
  rw [Fintype.sum_bool, gap, same, same]
  rcases le_total |d i true r| |d i false r| with hle | hle
  · rw [max_eq_right hle, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left hle, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

end
end BeeKEM.ShadowPrefix

#print axioms BeeKEM.ShadowPrefix.rotation_gap
#print axioms BeeKEM.ShadowPrefix.checks_iff
#print axioms BeeKEM.ShadowPrefix.resume
#print axioms BeeKEM.ShadowPrefix.blocks
#print axioms BeeKEM.ShadowPrefix.retry_bound
#print axioms BeeKEM.ShadowPrefix.forecast_bound
