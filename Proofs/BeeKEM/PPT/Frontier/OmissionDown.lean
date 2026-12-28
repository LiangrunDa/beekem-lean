module

public import Proofs.BeeKEM.PPT.Frontier.OmissionBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Omission

open Live Live.Wide Live.Wide.Select Levels Levels.Online

variable {M Q : Nat} {s t : Transcript (User M)}

private theorem chart_eq (D : Adaptive.Ordinal.Chart M Q) (eq : OperationTrace.Same s t) :
    D.policy.atLog s = D.policy.atLog t := by
  have count (j : Wide.Slot Q) (x : User M) :
      Adaptive.Ordinal.count s j x = Adaptive.Ordinal.count t j x := by
    unfold Adaptive.Ordinal.count Timing.counter
    congr 1
    ext u
    simp only [Finset.mem_filter,Scan.mem_updates,eq.dag,eq.update]
  unfold Adaptive.Policy.atLog
  apply congrArg D.policy.mask
  funext j
  change (D.row s j).value = (D.row t j).value
  rw [Bool.eq_iff_iff,D.row_iff,D.row_iff]
  simp only [eq.update,count]

private theorem wallet {k : Nat} {R : Mask M Q} (eq : OperationTrace.Same s t)
    (sub : Veil.Sub s.log t.log) (ok : R.OutsideWallet t.log k) :
    R.OutsideWallet s.log k := by
  intro x w leak
  have added : Scan.added s.log w x = Scan.added t.log w x := by
    ext j
    simp only [Scan.mem_added,← Roster.add_log,eq.log]
  have events : Scan.personalEvents s.log w x = Scan.personalEvents t.log w x := by
    ext j
    simp only [Scan.mem_personalEvents,← Roster.add_log,eq.log,eq.update]
  have issued (j : Nat) : Scan.issuedAfter s.log w x j = Scan.issuedAfter t.log w x j := by
    rw [Scan.issuedAfter,Scan.issuedAfter,events]
  have last : Scan.lastAdd s.log w x = Scan.lastAdd t.log w x := by
    rw [Scan.lastAdd,Scan.lastAdd,added]
  rw [← Scan.after_adds,issued,last,Scan.after_adds]
  simp only [issued,eq.update]
  exact ok x w (sub.compromise x w leak)

private theorem project_sub {U : Type} (k : Nat) (lo : 0 < k) {I J : Finset Nat}
    (sub : I ⊆ J) (d : Nat) (l : List (Query U)) :
    Veil.Sub (ScreenLog.project (Polar.mask _ k I) d l)
      (ScreenLog.project (Polar.mask _ k J) d l) := by
  induction l generalizing d with
  | nil => exact ⟨fun _ _ ↦ Iff.rfl,fun _ _ _ ↦ id,fun _ _ ↦ id⟩
  | cons r l ih =>
    rw [ScreenLog.project,ScreenLog.project]
    apply (ih (d+1)).cons
    cases r with
    | compromise x w =>
      by_cases hi : d ∈ I
      · left
        simp [ScreenLog.send,Polar.mask,hi,sub hi]
      by_cases hj : d ∈ J
      · right
        exact ⟨x,w,by simp [ScreenLog.send,Polar.mask,hi],
          by simp [ScreenLog.send,Polar.mask,hj,lo.ne']⟩
      left
      simp [ScreenLog.send,Polar.mask,hi,hj]
    | _ => exact Or.inl rfl

theorem down {M Q h : Nat} (hh : 0 < h) (e k : Nat) (lo : 0 < k) (i : Wide.Slot Q)
    (t : Transcript (User M)) {I J : Finset Nat} (sub : I ⊆ J) (ok : can hh e k i t J) :
    can hh e k i t I := by
  have eq : OperationTrace.Same (ScreenLog.masked (Polar.mask _ k I) t)
      (ScreenLog.masked (Polar.mask _ k J) t) :=
    ⟨rfl,(Influence.same k t I).log.trans (Influence.same k t J).log.symm⟩
  obtain ⟨j,free,le⟩ := ok
  refine ⟨j,?_⟩
  unfold Ranges.policy
  rw [chart_eq _ eq,Covers,eq.required]
  exact ⟨wallet eq (project_sub k lo sub 0 t.log) free,le⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Omission
