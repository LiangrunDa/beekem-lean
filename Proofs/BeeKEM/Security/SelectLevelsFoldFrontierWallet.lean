module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset TracePlan Online
open Participation (blind mem_blind)

variable {m q h k : Nat} {p : 0 < h} {i : Slot q}
    {s : View} {t : Transcript (User m)} {M : Mask m q}

theorem events {U : Type} (g : DAG) (qs rs : List (Query U)) :
    Roster.events (rs.filter (keep g qs)) = Roster.events rs := by
  unfold Roster.events
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    rw [List.filter_cons]
    split
    · simp only [List.filterMap_cons,ih]
    rename_i no
    have off : Roster.item x = none := by
      cases x <;> first | rfl | contradiction
    simp only [List.filterMap_cons,off,ih]

theorem same (t : Transcript (User m)) : OperationTrace.Same (scoreLog t) t :=
  ⟨rfl,events t.dag t.log t.log⟩

theorem visible (t : Transcript (User m)) : TracePlan.Visible (scoreLog t) := by
  intro x v yes
  obtain ⟨_,j,mem⟩ := (compromise x).mp yes
  obtain ⟨seen,a,up⟩ := ctou_seen mem
  exact ⟨j,seen,a,(update a _).mpr up⟩

theorem add (a b : User m) (j : Nat) :
    Query.add a b j ∈ (scoreLog t).log ↔ Query.add a b j ∈ t.log := by
  simp [scoreLog,prune,keep]

theorem issued (x : User m) (j : Nat) :
    Scan.issuedAfter (scoreLog t).log s x j = Scan.issuedAfter t.log s x j := by
  have eq : Scan.personalEvents (scoreLog t).log s x = Scan.personalEvents t.log s x := by
    ext r
    simp only [Scan.mem_personalEvents,add,(same t).update]
  rw [Scan.issuedAfter,Scan.issuedAfter,eq]

theorem count (x : User m) :
    Scan.later (scoreLog t).log s x (Scan.lastAdd (scoreLog t).log s x) =
      Scan.later t.log s x (Scan.lastAdd t.log s x) := by
  have eq : Scan.added (scoreLog t).log s x = Scan.added t.log s x := by
    ext r
    simp only [Scan.mem_added,add]
  rw [← Scan.after_adds,← Scan.after_adds,issued,Scan.lastAdd,Scan.lastAdd,eq]

theorem outside (pos : 0 < k) :
    M.OutsideWallet t.log k ↔ M.OutsideWallet (scoreLog t).log k ∧
      ∀ x ∈ blind t, M.initial x = false := by
  constructor
  · intro good
    constructor
    · intro x v yes
      rw [count]
      simp only [(same t).update,issued]
      exact good x v ((compromise x).mp yes).1
    intro x mem
    obtain ⟨v,yes,dark⟩ := mem_blind.mp mem
    apply Bool.eq_false_iff.mpr
    intro on
    have le := (good x v yes).1 on
    rw [no_later dark] at le
    exact pos.not_ge le
  rintro ⟨good,absent⟩ x v yes
  by_cases seen : (ctou t.dag t.log v).Nonempty
  · have ok := good x v ((compromise x).mpr ⟨yes,seen⟩)
    simp only [count,(same t).update,issued] at ok
    exact ok
  have none := empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp seen)
  exact ⟨fun on ↦ Bool.noConfusion ((absent x (mem_blind.mpr ⟨v,yes,none⟩)).symm.trans on),
    fun j _ hj up ↦ (none ⟨_,hj,x,up⟩).elim⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
