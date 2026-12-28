module

public import Proofs.BeeKEM.Security.PhaseWindowCausal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Relay

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}
open Timing
variable {i j : Wide.Slot q} {x : User m} {s : View}

variable {g : DAG} {qs : List (Query (User m))} {rows : Wide.Slot q → Bool}

def mask (m : Nat) (rows : Wide.Slot q → Bool) : Mask m q :=
  ⟨fun _ ↦ true, rows⟩

def Replaced (rows : Wide.Slot q → Bool) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ i, rows i = true → ∀ a, Query.update a (i.val+1) ∈ qs →
    ∀ b, b ≠ a → Roster.active g qs (i.val+1) b = true →
      ∀ j, rows j = false → j.val+1 ∈ g.past (i.val+1) → Query.update b (j.val+1) ∈ qs →
        ∃ e ∈ g.past (i.val+1), Query.update b e ∈ qs ∧ j.val+1 < e

theorem Replaced.rostered (h : Replaced rows g qs) : (mask m rows).Rostered g qs := by
  intro i marked
  refine ⟨fun _ _ ↦ rfl,?_⟩
  rintro j ⟨a,b,sent,ne,old,rot,last,source⟩
  change rows j = true
  by_contra no
  obtain ⟨e,prior,fresh,after⟩ := h i marked a sent b ne (active_of_source source)
    j (Bool.eq_false_iff.mpr no) old rot
  exact after.not_ge (last.2 e (Finset.mem_insert_of_mem prior) fresh)

def IssuedBy (rows : Wide.Slot q → Bool) (qs : List (Query (User m)))
    (x : User m) (s : View) (d : Nat) : Prop :=
  (∀ j ∈ s, ∀ a, Query.add a x j ∈ qs → j ≤ d) ∧
    ∀ j, rows j = true → j.val+1 ∈ s → Query.update x (j.val+1) ∈ qs → j.val+1 ≤ d

theorem IssuedBy.bound {d : Nat} (h : IssuedBy rows qs x s d) :
    Scan.lastSelected (mask m rows) qs x s ≤ d := by
  apply Scan.lastSelected_le
  intro e mem
  rcases Scan.mem_selectedIssues.mp mem with ⟨_,rfl⟩ | ⟨j,mark,seen,rot,rfl⟩
  · apply Finset.sup_le
    intro i hi
    obtain ⟨seen,a,join⟩ := Scan.mem_added.mp hi
    exact h.1 i seen a join
  · exact h.2 j mark seen rot

def Reached (rows : Wide.Slot q → Bool) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    ∃ d, Checkpoint qs d ∧ d ∈ s ∧ IssuedBy rows qs x s d

theorem Reached.suffix (h : Reached rows qs) (real : Actual g qs) :
    BySuffix (mask m rows) g qs := by
  intro x s leak _
  obtain ⟨d,point,seen,cap⟩ := h x s leak
  exact Suffix.of_number point seen (real.closed _ _ leak) cap.bound

def Overlap (rows : Wide.Slot q → Bool) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    ∃ d r, Asked qs d ∧ ¬ Early g qs d s ∧ IssuedBy rows qs x s r ∧
      ∀ j ∈ s, Query.update x j ∈ qs → j ≤ r → j ∈ g.atEvent d

theorem Overlap.suffix (h : Overlap rows g qs) (real : Actual g qs) :
    BySuffix (mask m rows) g qs := by
  intro x s leak _
  obtain ⟨d,r,ask,late,cap,within⟩ := h x s leak
  exact Suffix.of_separate ask late (real.closed _ _ leak)
    fun j mem up le ↦ within j mem up (le.trans cap.bound)

theorem usable_of_suffix (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (fresh : Replaced rows t.dag t.log) (seen : BySuffix (mask m rows) t.dag t.log) :
    usable k t (mask m rows) :=
  ⟨fresh.rostered,seen.uniform real k safe⟩

theorem delivered_cover (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (fresh : Replaced rows t.dag t.log) (seen : Reached rows t.log)
    (selected : ∀ i, target lo hi use t.log i → rows i = true) :
    cover lo hi use k t (mask m rows) :=
  ⟨selected,usable_of_suffix real safe fresh (seen.suffix real)⟩

theorem overlap_cover (real : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (fresh : Replaced rows t.dag t.log) (seen : Overlap rows t.dag t.log)
    (selected : ∀ i, target lo hi use t.log i → rows i = true) :
    cover lo hi use k t (mask m rows) :=
  ⟨selected,usable_of_suffix real safe fresh (seen.suffix real)⟩

end Relay

end Proofs.BeeKEM.Security.Live.Phase
