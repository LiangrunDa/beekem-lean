module

public import Proofs.BeeKEM.Security.GeneralOperationLog

@[expose] public section

namespace BeeKEMVariants

inductive Port (ι : Type) where
  | expose (e : ι)
  | header (i e : ι)
  | challenge (i : ι)
  | reveal (i : ι)
  deriving DecidableEq

variable {ι K B : Type}

structure Tape (ι K B : Type) where
  secret : ι → K
  box : ι → ι → B
  test : ι → B
  real : ι → B

def Tape.read (d : Tape ι K B) : Port ι → K ⊕ B
  | .expose e => .inl (d.secret e)
  | .header i e => .inr (d.box i e)
  | .challenge i => .inr (d.test i)
  | .reveal i => .inr (d.real i)

structure Leaf (ι : Type) where
  bit : Bool
  seen : List (Port ι)

def Leaf.Valid (r : Leaf ι) : Prop :=
  r.bit = true → ∀ i, .challenge i ∈ r.seen →
    .reveal i ∉ r.seen ∧ ∀ e, .header i e ∈ r.seen → .expose e ∉ r.seen

inductive QueryTree (ι K B : Type) where
  | done (b : Bool)
  | ask (a : Port ι) (next : K ⊕ B → QueryTree ι K B)

def QueryTree.run (d : Tape ι K B) : QueryTree ι K B → Leaf ι
  | .done b => ⟨b, []⟩
  | .ask a next =>
    let r := run d (next (d.read a))
    ⟨r.bit, a :: r.seen⟩

def LocalRead (run : Tape ι K B → Leaf ι) : Prop :=
  ∀ d f, (∀ a ∈ (run d).seen, d.read a = f.read a) → run d = run f

theorem QueryTree.localRead (t : QueryTree ι K B) :
    LocalRead (fun d ↦ t.run d) := by
  intro d f
  induction t with
  | done => intro _; rfl
  | ask a next ih =>
    simp only [run]
    intro h
    have eq := h a (List.mem_cons_self ..)
    have tail := ih (d.read a) (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    dsimp only at tail
    rw [← eq, tail]

namespace Leaf

variable [DecidableEq ι]

def value (r : Leaf ι) : ℝ := if r.bit then 1 else 0

def line (i : ι) (r : Leaf ι) : ℝ :=
  if .challenge i ∈ r.seen then r.value else 0

def cell (i e : ι) (r : Leaf ι) : ℝ :=
  if .header i e ∈ r.seen then r.line i else 0

theorem cell_hit {i e : ι} {r : Leaf ι} (h : r.cell i e ≠ 0) :
    r.bit = true ∧ .challenge i ∈ r.seen ∧ .header i e ∈ r.seen := by
  by_cases h₁ : Port.header i e ∈ r.seen
  · by_cases h₂ : Port.challenge i ∈ r.seen
    · by_cases h₃ : r.bit = true
      · exact ⟨h₃,h₂,h₁⟩
      · simp [cell, line, value, h₁, h₂, h₃] at h
    · simp [cell, line, h₁, h₂] at h
  · simp [cell, h₁] at h

end Leaf

namespace LocalRead

variable {R : Tape ι K B → Leaf ι} (h : LocalRead R)
  {d f : Tape ι K B} {a : Port ι}

include h

theorem same (off : ∀ p, p ≠ a → d.read p = f.read p)
    (skip : a ∉ (R d).seen) : R d = R f :=
  h d f fun p hp ↦ off p (fun eq ↦ skip (eq ▸ hp))

theorem unread (off : ∀ p, p ≠ a → d.read p = f.read p)
    (score : Leaf ι → ℝ)
    (skip : ∀ y, (R y).Valid → score (R y) ≠ 0 → a ∉ (R y).seen)
    (good : (R d).Valid) (also : (R f).Valid) :
    score (R d) = score (R f) := by
  by_cases hd : score (R d) = 0
  · by_cases hf : score (R f) = 0
    · exact hd.trans hf.symm
    exact congrArg score (h.same (d := f) (f := d) (fun p ne ↦ (off p ne).symm)
      (skip f also hf)).symm
  exact congrArg score (h.same off (skip d good hd))

variable [DecidableEq ι]

theorem gate (off : ∀ p, p ≠ a → d.read p = f.read p) (s : Leaf ι → ℝ) :
    s (R d) - s (R f) =
      (if a ∈ (R d).seen then s (R d) else 0) -
      (if a ∈ (R f).seen then s (R f) else 0) := by
  by_cases hd : a ∈ (R d).seen
  · by_cases hf : a ∈ (R f).seen
    · rw [ite_eq_left hd, ite_eq_left hf]
    have eq := h.same (d := f) (f := d) (fun p ne ↦ (off p ne).symm) hf
    rw [eq,sub_self,sub_self]
  rw [h.same off hd,sub_self,sub_self]

theorem fill {i e : ι} (off : ∀ p, p ≠ .expose e → d.read p = f.read p)
    (good : (R d).Valid) (also : (R f).Valid) :
    (R d).cell i e = (R f).cell i e := by
  apply h.unread off (Leaf.cell i e) _ good also
  intro y ok nz
  obtain ⟨yes, hit, use⟩ := Leaf.cell_hit nz
  exact (ok yes i hit).2 e use

theorem mask {i : ι} (off : ∀ p, p ≠ .reveal i → d.read p = f.read p)
    (good : (R d).Valid) (also : (R f).Valid) :
    (R d).line i = (R f).line i := by
  apply h.unread off (Leaf.line i) _ good also
  intro y ok nz
  by_cases hit : Port.challenge i ∈ (R y).seen
  · by_cases yes : (R y).bit = true
    · exact (ok yes i hit).1
    simp [Leaf.line,Leaf.value,hit,yes] at nz
  simp [Leaf.line,hit] at nz

end LocalRead

open Proofs.BeeKEM Proofs.BeeKEM.Security

structure Record {U : Type} (g : DAG) (all : View) (qs : List (Query U))
    (k : Nat) (index : ι → Nat) (out : Leaf ι) : Prop where
  closed : g.Closed all
  ordered : ∀ x, OrderedRotations g (operationLog all qs) x
  unique : ∀ x y i, Query.update x i ∈ operationLog all qs →
    Query.update y i ∈ operationLog all qs → x = y
  score : out.bit = true → BeePred g k qs
  once : ∀ i, Port.challenge i ∈ out.seen → Port.reveal i ∉ out.seen
  asked : ∀ i, Port.challenge i ∈ out.seen →
    ∃ u n, Query.challenge u n (index i) ∈ operationLog all qs
  issued : ∀ i e, Port.header i e ∈ out.seen → ∃ x,
    index e ∈ rotations (operationLog all qs) (g.atEvent (index i)) x ∧
    ∀ j ∈ rotations (operationLog all qs) (g.atEvent (index i)) x, j ≤ index e
  wallet : ∀ e, Port.expose e ∈ out.seen → ∃ x s,
    Query.compromise x s ∈ operationLog all qs ∧ g.Closed s ∧
    index e ∈ ((rotations (operationLog all qs) s x).sort (· ≥ ·)).take k

theorem Record.valid {U : Type} {g : DAG} {all : View} {qs : List (Query U)}
    {k : Nat} {index : ι → Nat} {out : Leaf ι}
    (w : Record g all qs k index out) : out.Valid := by
  intro win i hit
  refine ⟨w.once i hit, ?_⟩
  intro e hdr key
  obtain ⟨x, here, last⟩ := w.issued i e hdr
  obtain ⟨y, s, comp, closed, kept⟩ := w.wallet e key
  obtain ⟨a, n, ask⟩ := w.asked i hit
  have hx := mem_rotations.mp here
  have hy := mem_rotations.mp ((Finset.mem_sort _).mp (List.mem_of_mem_take kept))
  obtain rfl := w.unique x y _ hx.2 hy.2
  obtain ⟨j, hu, later, hj⟩ :=
    ((w.score win).operations w.closed).rotation_separation closed (w.ordered x)
      ask comp kept hx.1
  exact (g.ranked later).not_ge (last j (mem_rotations.mpr ⟨hj,hu⟩))

end BeeKEMVariants
