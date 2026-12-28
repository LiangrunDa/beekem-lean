module

public import Proofs.BeeKEM.Security.NeighborhoodPublic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

def mask (omitUser : Option (User m)) (lo i : Slot q) : Mask m q where
  initial b := decide (some b ≠ omitUser)
  row j := decide (min lo i ≤ j ∧ j ≤ i)

theorem row_iff {omitUser : Option (User m)} {lo i j : Slot q} (start : lo ≤ i) :
    (mask omitUser lo i).row j = true ↔ lo ≤ j ∧ j ≤ i := by
  simp only [mask, min_eq_left start, decide_eq_true_eq]

theorem active (omitUser : Option (User m)) (lo i : Slot q) :
    (mask omitUser lo i).row i = true :=
  decide_eq_true ⟨min_le_right _ _, le_rfl⟩

def width (m q : Nat) := (m+2)*(q+1)

def index (omitUser : Option (User m)) (lo : Slot q) : Fin (width m q) :=
  finProdFinEquiv ((finSuccEquiv _).symm omitUser,lo)

def menu (m q : Nat) : Menu m q (width m q) where
  mask i a :=
    let p : Fin (m+2) × Slot q := finProdFinEquiv.symm a
    mask (finSuccEquiv _ p.1) p.2 i
  active _ _ := active _ _ _
  fallback := ⟨0, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩

theorem entry (omitUser : Option (User m)) (lo i : Slot q) :
    (menu m q).mask i (index omitUser lo) = mask omitUser lo i := by
  simp only [menu, index, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  (pm.add (PolyBound.const 2)).mul (pq.add (PolyBound.const 1))

variable (g : DAG) (qs : List (Query (User m))) (lo i : Slot q)

def Replaced : Prop :=
  ∀ j : Slot q, lo ≤ j → j ≤ i → ∀ a, Query.update a (j.val+1) ∈ qs →
    ∀ b, b ≠ a → ∀ u : Slot q, u < lo → u.val+1 ∈ g.past (j.val+1) →
    Query.update b (u.val+1) ∈ qs →
      ∃ e ∈ g.past (j.val+1), lo.val+1 ≤ e ∧ Query.update b e ∈ qs

def Retired (x : User m) : Prop :=
  ∀ j : Slot q, lo ≤ j → j ≤ i → ∀ a, Query.update a (j.val+1) ∈ qs →
    x ≠ a → Entered qs (g.past (j.val+1)) x → Renewed qs (g.past (j.val+1)) x

variable {g qs lo i} {u : Option (User m)} {x : User m} {k : Nat}

theorem required (start : lo ≤ i) (rows : Replaced g qs lo i)
    (init : ∀ b, some b = u → Retired g qs lo i b) : (mask u lo i).Required g qs := by
  intro j selected
  obtain ⟨left, right⟩ := (row_iff start).mp selected
  constructor
  · rintro b ⟨a, sent, ne, entered, old⟩
    exact decide_eq_true fun eq ↦ old (init b eq j left right a sent ne entered)
  · intro l dep
    refine (row_iff start).mpr ⟨le_of_not_gt fun earlier ↦ ?_, dep.lt.le.trans right⟩
    obtain ⟨a, b, sent, ne, past, rot, last⟩ := dep
    obtain ⟨e, he, late, ev⟩ := rows j left right a sent b ne l earlier past rot
    have bound := last.2 e (Finset.mem_insert_of_mem he) ev
    exact (Nat.succ_lt_succ (show l.val < lo.val from earlier)).not_ge (late.trans bound)

theorem timed (start : lo ≤ i)
    (init : ∀ b, some b ≠ u → Archive.InitialGone qs k (i.val+1) b)
    (history : Archive.OutsideOrLast g qs k lo.val (i.val+1)) :
    (mask u lo i).Timed g qs k (i.val+1) := by
  refine ⟨fun b h ↦ init b (of_decide_eq_true h), ?_⟩
  intro j selected b s leak seen rot
  obtain ⟨left, right⟩ := (row_iff start).mp selected
  by_cases got : i.val+1 ∈ s
  · exact .inl ⟨got, fun past ↦ (Nat.succ_le_succ (show j.val ≤ i.val from right)).not_gt
      (g.ranked past)⟩
  · exact .inr (.inr (history b s leak got _ seen rot (Nat.lt_succ_of_le left)
      (Nat.succ_le_succ right)))

theorem covers {t : Transcript (User m)} (start : lo ≤ i) (rows : Replaced t.dag t.log lo i)
    (leaf : ∀ b, some b = u → Retired t.dag t.log lo i b)
    (init : ∀ b, some b ≠ u → Archive.InitialGone t.log k (i.val+1) b)
    (history : Archive.OutsideOrLast t.dag t.log k lo.val (i.val+1)) :
    (menu m q).CoversRequired k i t := by
  refine ⟨index u lo, ?_⟩
  rw [entry]
  exact ⟨required start rows leaf, timed start init history⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Interval
