module

public import Proofs.BeeKEM.PPT.Frontier.InfluenceBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Influence

open Live Live.Wide Live.Wide.Select Levels Levels.Online

private theorem events {U : Type} (p : Veil.Plan U) (d : Nat) (l : List (Query U)) :
    Roster.events (ScreenLog.project p d l) = Roster.events l := by
  unfold Roster.events
  induction l generalizing d with
  | nil => rfl
  | cons e l ih =>
    have eq : Roster.item (ScreenLog.send p d e) = Roster.item e := by
      cases e <;> try rfl
      rw [ScreenLog.send]
      split <;> rfl
    simp only [ScreenLog.project,List.filterMap_cons,eq,ih]

theorem same {M : Nat} (k : Nat) (t : Transcript (User M)) (I : Finset Nat) :
    OperationTrace.Same (ScreenLog.masked (Polar.mask _ k I) t) t :=
  ⟨rfl,events _ _ _⟩

private theorem head_iff {U : Type} (k : Nat) (pos : 0 < k) (d : Nat) (e : Query U)
    (I : Finset Nat) (u : U) (s : View) :
    Query.compromise u s = ScreenLog.send (Polar.mask U k I) d e ↔
      Query.compromise u s = e ∧ d ∈ I := by
  cases e <;> by_cases h : d ∈ I <;> simp [ScreenLog.send, Polar.mask, h, pos.ne']

private theorem compromise {U : Type} (k : Nat) (pos : 0 < k) (d : Nat) (l : List (Query U))
    (I : Finset Nat) (u : U) (s : View) :
    Query.compromise u s ∈ ScreenLog.project (Polar.mask _ k I) d l ↔
      ∃ x ∈ I, Query.compromise u s ∈ ScreenLog.project (Polar.mask _ k {x}) d l := by
  induction l generalizing d with
  | nil => simp [ScreenLog.project]
  | cons e l ih =>
    simp only [ScreenLog.project,List.mem_cons,head_iff k pos,Finset.mem_singleton]
    rw [ih (d+1)]
    constructor
    · rintro (⟨eq,hd⟩ | ⟨x,hx,mem⟩)
      · exact ⟨d,hd,Or.inl ⟨eq,rfl⟩⟩
      · exact ⟨x,hx,Or.inr mem⟩
    · rintro ⟨x,hx,⟨eq,rfl⟩ | mem⟩
      · exact Or.inl ⟨eq,hx⟩
      · exact Or.inr ⟨x,hx,mem⟩

private theorem outside {M Q : Nat} (k : Nat) (pos : 0 < k) (t : Transcript (User M))
    (I : Finset Nat) (R : Mask M Q) :
    R.OutsideWallet (ScreenLog.masked (Polar.mask _ k I) t).log k ↔
      ∀ x ∈ I, R.OutsideWallet (ScreenLog.masked (Polar.mask _ k {x}) t).log k := by
  let log (J : Finset Nat) := (ScreenLog.masked (Polar.mask _ k J) t).log
  have add (J) (a b : User M) (j : Nat) :
      Query.add a b j ∈ log J ↔ Query.add a b j ∈ t.log := by
    unfold log
    rw [← Roster.add_log,← Roster.add_log,(same k t J).log]
  have up (J) (x : User M) (j : Nat) : Query.update x j ∈ log J ↔ Query.update x j ∈ t.log :=
    (same k t J).update x j
  have issued (J) (s : View) (x : User M) (j : Nat) :
      Scan.issuedAfter (log J) s x j = Scan.issuedAfter t.log s x j := by
    have eq : Scan.personalEvents (log J) s x = Scan.personalEvents t.log s x := by
      ext l
      simp only [Scan.mem_personalEvents,add,up]
    rw [Scan.issuedAfter,Scan.issuedAfter,eq]
  have count (J) (s : View) (x : User M) :
      Scan.later (log J) s x (Scan.lastAdd (log J) s x) =
        Scan.later t.log s x (Scan.lastAdd t.log s x) := by
    have eq : Scan.added (log J) s x = Scan.added t.log s x := by
      ext l
      simp only [Scan.mem_added,add]
    rw [← Scan.after_adds,← Scan.after_adds,issued,Scan.lastAdd,Scan.lastAdd,eq]
  change R.OutsideWallet (log I) k ↔ ∀ x ∈ I, R.OutsideWallet (log {x}) k
  simp only [Mask.OutsideWallet,count,up,issued]
  constructor
  · intro good x hx u s mem
    exact good u s ((compromise k pos 0 t.log I u s).mpr ⟨x,hx,mem⟩)
  · intro good u s mem
    obtain ⟨x,hx,hit⟩ := (compromise k pos 0 t.log I u s).mp mem
    exact good x hx u s hit

theorem projected_full {M Q h : Nat} (hh : 0 < h) (k : Nat) (pos : 0 < k)
    (i : Wide.Slot Q) (t : Transcript (User M)) (I : Finset Nat) :
    Cuts.Full hh k i (ScreenLog.masked (Polar.mask _ k I) t) ↔
      TracePlan.Feasible h i t ∧
      ∀ x ∈ I, Cuts.Full hh k i (ScreenLog.masked (Polar.mask _ k {x}) t) := by
  have step (J : Finset Nat) :
      Cuts.Full hh k i (ScreenLog.masked (Polar.mask _ k J) t) ↔
        TracePlan.Feasible h i t ∧ (TracePlan.required hh i t).leaves.OutsideWallet
          (ScreenLog.masked (Polar.mask _ k J) t).log k := by
    rw [Cuts.Full,TracePlan.full_iff hh,(same k t J).feasible,(same k t J).required]
  simp only [step]
  rw [outside k pos t I]
  exact ⟨fun h ↦ ⟨h.1,fun x hx ↦ ⟨h.1,h.2 x hx⟩⟩,fun h ↦ ⟨h.1,fun x hx ↦ (h.2 x hx).2⟩⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Influence
