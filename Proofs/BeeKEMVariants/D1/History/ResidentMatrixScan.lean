module

public import Proofs.BeeKEMVariants.D1.History.ResidentMatrixInput

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

def rowNumber (n : ℕ) : Fin K ↪ ℕ where
  toFun := real n
  inj' := by
    intro i j eq
    apply Fin.ext
    unfold real number at eq
    omega

theorem separated (j : Fin (3*n)) (i : Fin K) : (schedule K n).old j ≠ real n i := by
  let d := schedule K n
  have earlier := (execute (roles K n) d.initial).hist.before ((D1Resident.main_stock d).known j)
  rw [d.count] at earlier
  change d.old j ≠ _
  unfold real number
  omega

noncomputable def questions (n : ℕ) (order : List (Fin K)) :=
  order.map (query n)

noncomputable def current (A : Board K n) (v : Fin n → Bool) (order : List (Fin K)) :=
  Ledger.run (readyState A v) (questions n order)

noncomputable def inbox (A : Board K n) (v : Fin n → Bool) (order : List (Fin K)) :=
  (current A v order).hist.inbox (station K n)

structure Snapshot (A : Board K n) (v : Fin n → Bool) (order : List (Fin K)) : Prop where
  seen : (current A v order).hist.seen = (readyState A v).hist.seen
  small : Small (current A v order).hist
  alone : Scene (current A v order).hist (inbox A v order) {station K n}
  base : D1Resident.common (schedule K n) ⊆ inbox A v order
  old : ∀ j, (schedule K n).old j ∈ inbox A v order ↔ j ∈ stream v
  asked : ∀ i : Fin K, real n i ∈ inbox A v order ↔ i ∈ order ∧ product A v i = false

variable (A : Board K n) (v : Fin n → Bool) (order : List (Fin K))

theorem empty : Snapshot A v [] := by
  have entry := input_ok A v
  refine ⟨rfl,D1Resident.small _ _ _ (stream_nodup v),entry.alone,?_,entry.oldBox,?_⟩
  · change D1Resident.common (schedule K n) ⊆ (readyState A v).hist.inbox (roles K n).root
    rw [readyState,D1Resident.box _ _ _ (stream_nodup v)]
    exact Finset.subset_union_left
  intro i
  exact iff_of_false (entry.newBox i) (fun h ↦ List.not_mem_nil h.1)

theorem progress : Ledger.Progress (readyState A v) (current A v order) :=
  Ledger.run_progress ..

theorem step_eq (i : Fin K) :
    current A v (order ++ [i]) = Ledger.step (current A v order) (query n i) := by
  rw [current,questions,List.map_append,Ledger.run_append]
  rfl

theorem posted (i : Fin K) :
    Posted (current A v order) (roles K n) (schedule K n).old (schedule K n).common
      (schedule K n).num (selections A) i (real n i) :=
  (trial A v i).sent.later (progress A v order)

namespace Snapshot

variable {A v order} (s : Snapshot A v order)
include s

theorem stable : D1Resident.Resident (current A v order).hist (station K n) :=
  (input_ok A v).root.quiet (progress A v order).hist s.seen

theorem old_auth (j : Fin (3*n)) :
    D1Resident.Authorized (current A v order).hist ((schedule K n).old j) (station K n) :=
  (old_ready A v j).1.later (progress A v order).hist s.stable

theorem row_auth (i : Fin K) :
    D1Resident.Authorized (current A v order).hist (real n i) (station K n) :=
  (new_ready A v i).1.later (progress A v order).hist s.stable

theorem subset (i : Fin K) :
    (current A v order).hist.dag.past (real n i) ⊆ inbox A v order ↔ product A v i = false := by
  rw [(posted A v order i).past,← subset_iff]
  constructor
  · intro sub j hj
    exact List.mem_toFinset.mpr ((s.old j).mp
      (sub (Finset.mem_union_right _ (Finset.mem_map_of_mem (schedule K n).old hj))))
  intro yes
  apply Finset.union_subset ((certified K n).all i |>.trans s.base)
  intro j hj
  obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
  exact (s.old l).mpr (List.mem_toFinset.mp (yes hl))

theorem fresh {i : Fin K} (new : i ∉ order) : real n i ∉ inbox A v order :=
  fun hit ↦ new ((s.asked i).mp hit).1

theorem admits_row {i : Fin K} (new : i ∉ order) :
    Ledger.delivery (current A v order) ((roles K n).a i) ((schedule K n).num i)
      (station K n) = some (real n i) ↔ product A v i = false := by
  have e := posted A v order i
  exact (TransportReview.ordinary e.index (s.row_auth i).seen (s.fresh new) e.event
    (s.alone.inside _ (Finset.mem_singleton_self _))
    (s.alone.clean _ (Finset.mem_singleton_self _)).empty).trans (s.subset i)

theorem decision {i : Fin K} (new : i ∉ order) :
    Ledger.plan (current A v order) (query n i) =
      if product A v i = false then .receive (station K n) (real n i) else .deny := by
  have idx := (posted A v order i).index
  have gate : Ready (current A v order).hist (real n i) (station K n) ↔ product A v i = false := by
    rw [← s.admits_row new,Ledger.delivery_iff]
    exact (and_iff_right idx).symm
  by_cases h : product A v i = false
  · rw [ite_eq_left h]
    exact accept idx (gate.mpr h)
  rw [ite_eq_right h,query,D1Resident.request,Ledger.plan,Ledger.delivery,idx]
  have no := mt gate.mp h
  simp [Option.filter,Ready,station] at no ⊢
  simp [no]

end Snapshot

namespace Snapshot

variable {A v order} (s : Snapshot A v order)
include s

theorem next_hist {i : Fin K} (new : i ∉ order) :
    let g := (current A v order).hist
    (current A v (order ++ [i])).hist =
      if product A v i = false then g.receive (station K n) (real n i) else g := by
  rw [step_eq]
  change Ledger.nextHist (current A v order)
    (Ledger.plan (current A v order) (query n i)) = _
  rw [s.decision new]
  split <;> rfl

theorem next_box {i : Fin K} (new : i ∉ order) :
    inbox A v (order ++ [i]) =
      if product A v i = false then insert (real n i) (inbox A v order) else inbox A v order := by
  rw [inbox,s.next_hist new]
  split
  · rename_i yes
    exact receive_full (s.row_auth i).seen ((s.subset i).mpr yes)
  rfl

theorem next_scene {i : Fin K} (new : i ∉ order) :
    Scene (current A v (order ++ [i])).hist (inbox A v (order ++ [i])) {station K n} := by
  rw [s.next_box new,s.next_hist new]
  split
  · rename_i yes
    exact (s.alone.rotate (s.row_auth i).seen (s.fresh new) ((s.subset i).mpr yes)
      (posted A v order i).event).later (History.receive_extends ..)
  exact s.alone

theorem append {i : Fin K} (new : i ∉ order) : Snapshot A v (order ++ [i]) := by
  refine ⟨?_,?_,s.next_scene new,?_,?_,?_⟩
  · rw [s.next_hist new]
    split <;> exact s.seen
  · rw [s.next_hist new]
    split <;> exact s.small
  · rw [s.next_box new]
    split
    · exact s.base.trans (Finset.subset_insert ..)
    exact s.base
  · intro j
    rw [s.next_box new]
    split
    · rw [Finset.mem_insert,or_iff_right (separated j i),s.old]
    exact s.old j
  intro j
  have inject : real n j = real n i ↔ j = i := (rowNumber n).injective.eq_iff
  rw [s.next_box new,List.mem_append,List.mem_singleton]
  by_cases eq : j = i
  · subst j
    have no := s.fresh new
    cases product A v i <;> simp [no]
  split
  · rw [Finset.mem_insert,inject,or_iff_right eq,or_iff_left eq,s.asked]
  rw [or_iff_left eq,s.asked]

end Snapshot

theorem snapshot (once : order.Nodup) : Snapshot A v order := by
  induction order using List.reverseRecOn with
  | nil => exact empty A v
  | append_singleton order i ih =>
    have split := List.nodup_append.mp once
    exact (ih split.1).append (fun h ↦ split.2.2 i h i (List.mem_singleton_self _) rfl)

end BeeKEMVariants.Dynamic.D1ResidentMatrix
