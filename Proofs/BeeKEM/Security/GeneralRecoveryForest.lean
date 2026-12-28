module

public import Proofs.BeeKEM.Security.GeneralRecoverySelective

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open Timing

variable {m q k : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q} {i j : Slot q}

def combined (q : Nat) (g : DAG) (qs : List (Query (User m))) : Mask m q where
  initial x := (List.finRange (q+1)).any fun i ↦
    decide (i.val+1 ∈ Scan.points qs) && (rosterLeast g qs i).initial x
  row j := (List.finRange (q+1)).any fun i ↦
    decide (i.val+1 ∈ Scan.points qs) && (rosterLeast g qs i).row j

theorem combined_initial : (combined q g qs).initial x = true ↔
    ∃ i : Slot q, Checkpoint qs (i.val+1) ∧ RosterNeeds g qs i x := by
  simp only [combined, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Scan.mem_points, rosterLeast_initial]

theorem combined_row : (combined q g qs).row j = true ↔
    ∃ i : Slot q, Checkpoint qs (i.val+1) ∧ RosterDepends g qs i j := by
  simp only [combined, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Scan.mem_points, rosterLeast_row]

theorem combined_target (point : Checkpoint qs (i.val+1)) : (combined q g qs).row i = true :=
  combined_row.mpr ⟨i, point, .refl⟩

theorem combined_rostered (q : Nat) (g : DAG) (qs : List (Query (User m))) :
    (combined q g qs).Rostered g qs := by
  intro l selected
  obtain ⟨a, point, path⟩ := combined_row.mp selected
  exact ⟨fun b need ↦ combined_initial.mpr ⟨a, point, l, path, need⟩,
    fun b edge ↦ combined_row.mpr ⟨a, point, path.tail edge⟩⟩

theorem combined_minimal (ok : M.Rostered g qs)
    (targets : ∀ i, Checkpoint qs (i.val+1) → M.row i = true) :
    (∀ x, (combined q g qs).initial x = true → M.initial x = true) ∧
    (∀ j, (combined q g qs).row j = true → M.row j = true) := by
  constructor
  · intro b marked
    obtain ⟨i, target, need⟩ := combined_initial.mp marked
    exact ok.initial (targets i target) need
  · intro l selected
    obtain ⟨i, target, path⟩ := combined_row.mp selected
    exact ok.row (targets i target) path

theorem combined_iff : (combined q g qs).OutsideWallet qs k ↔
    ∀ i : Slot q, Checkpoint qs (i.val+1) → (rosterLeast g qs i).OutsideWallet qs k := by
  constructor
  · exact fun ok _ point ↦ rosterLeast_wallet (combined_rostered _ _ _) (combined_target point) ok
  · intro all b v leak
    constructor
    · intro marked
      obtain ⟨i, point, need⟩ := combined_initial.mp marked
      exact (all i point b v leak).1 (rosterLeast_initial.mpr need)
    · intro l selected
      obtain ⟨i, point, path⟩ := combined_row.mp selected
      exact (all i point b v leak).2 l (rosterLeast_row.mpr path)

theorem combined_exists : (combined q g qs).OutsideWallet qs k ↔
    ∃ T : Mask m q, (∀ i, Checkpoint qs (i.val+1) → T.row i = true) ∧
      T.Rostered g qs ∧ T.OutsideWallet qs k := by
  constructor
  · exact fun ok ↦ ⟨_, fun _ ↦ combined_target, combined_rostered _ _ _, ok⟩
  · rintro ⟨T, active, chosen, free⟩
    obtain ⟨initial, rows⟩ := combined_minimal chosen active
    exact free.down initial rows

theorem combined_uniform : (combined q g qs).UniformWallet g qs ↔
    ∀ i : Slot q, Checkpoint qs (i.val+1) → Scan.uniformClear g qs i = true := by
  constructor
  · exact fun all i point ↦ Scan.uniformClear_iff.mpr fun k safe ↦
      Scan.outsideWallet_iff.mpr (combined_iff.mp (all k safe) i point)
  · exact fun all k safe ↦ combined_iff.mpr fun i point ↦
      Scan.outsideWallet_iff.mp (Scan.uniformClear_iff.mp (all i point) k safe)

theorem combined_iff_review (log : EntryLog g qs) (safe : BeePred g k qs) :
    (combined q g qs).OutsideWallet qs k ↔
      ∀ i : Slot q, Checkpoint qs (i.val+1) → Review g qs k i := by
  rw [combined_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro point
  rw [Timing.review_iff log safe point, Scan.walletClear, Scan.outsideWallet_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select
