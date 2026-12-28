module

public import Proofs.BeeKEM.Security.CommonPackPrefix
public import Proofs.BeeKEM.Security.LiveMultiBound
public import Proofs.BeeKEM.Security.LivePublicRoute

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h : Nat} {s i : Slot q} {M N : Mask m q}

def Limited (s : Slot q) (st : Public.State (User m) P) := Public.boundary st.1 ≤ s.val+1

theorem Limited.start (s : Slot q) : Limited (P := P) (m := m) s (none, ∅) :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem record_eq (I J : Public.Inputs (User m) P) (k : Nat) (st : Public.State (User m) P)
    (r : Request (User m)) :
    r.record (I.plain k st r) = r.record (J.plain k st r) := by
  obtain ⟨st,used⟩ := st
  cases r with
  | add | update =>
    cases st with
    | none => rfl
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record]
      split <;> rfl
  | create _ xs => cases st <;> cases xs <;> rfl
  | _ => cases st <;> rfl

theorem ends_eq (s : Slot q) (I J : Public.Inputs (User m) P) (k : Nat)
    (st : Public.State (User m) P) (r : Request (User m)) :
    endsAt s (r.record (I.plain k st r)) = endsAt s (r.record (J.plain k st r)) :=
  congrArg _ (record_eq I J k st r)

variable {I J : Public.Inputs (User m) P} {k : Nat} {st : Public.State (User m) P}
    {r : Request (User m)}

theorem issued_bound {g : Public.Group (User m) P} (u : User m) (msg : Message (User m) P)
    (bound : g.rank ≤ s.val+1) :
    decide ((g.issue u msg).op = s.val+1) = true ↔
      ¬ Public.boundary (g.issue u msg).state ≤ s.val+1 := by
  rw [g.issue_rank,decide_eq_true_eq]
  change g.rank = s.val+1 ↔ _
  omega

theorem rank_before {g : Public.Group (User m) P} (bound : g.rank ≤ s.val+1)
    (go : decide (g.rank = s.val+1) = false) : 0 < g.rank ∧ g.rank ≤ s.val := by
  rw [decide_eq_false_iff_not] at go
  exact ⟨Nat.succ_pos _,by omega⟩

namespace Limited

variable (bound : Limited s st)
include bound

theorem ends :
    endsAt s (r.record (I.plain k st r)) = true ↔ ¬ Limited s (I.plain k st r).state := by
  obtain ⟨st,used⟩ := st
  cases r with
  | create _ xs =>
    cases st <;> cases xs <;> exact iff_of_false Bool.false_ne_true (not_not_intro bound)
  | deliver u c x =>
    cases st with
    | none => exact iff_of_false Bool.false_ne_true (not_not_intro bound)
    | some g =>
      apply iff_of_false Bool.false_ne_true
      exact not_not_intro ((g.deliver_rank u c x).trans_le bound)
  | add | remove | update =>
    cases st with
    | none => exact iff_of_false Bool.false_ne_true (not_not_intro bound)
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record,endsAt,Limited]
      split
      · exact issued_bound _ _ bound
      · simp only [Public.denied, Nat.zero_ne_add_one,decide_false,Bool.false_eq_true,
          false_iff,not_not]
        exact bound
  | _ => exact iff_of_false Bool.false_ne_true (not_not_intro bound)

theorem step (go : endsAt s (r.record (I.plain k st r)) = false) :
    Limited s (I.plain k st r).state :=
  by_contra fun no ↦ Bool.false_ne_true (go.symm.trans (bound.ends.mpr no))

theorem root {p : Public.Root (User m) P} (hit : (I.plain k st r).reply = .inr (some p)) :
    p.op ≤ s.val := by
  cases r with
  | challenge u c | reveal u c =>
    obtain ⟨_,_,g,found,_,mem,_⟩ := Public.address (s := st) (u := u) (c := c) (Sum.inr.inj hit)
    unfold Limited at bound
    rw [found] at bound
    exact Nat.le_of_lt_succ ((lt_nextId mem).trans_le bound)
  | _ => cases hit

theorem published {a : Nat} {e : Entry (User m) P}
    (go : endsAt s (r.record (I.plain k st r)) = false)
    (hit : (I.plain k st r).reply = .inl (.published a e)) :
    0 < e.id ∧ e.id ≤ s.val := by
  obtain ⟨st,used⟩ := st
  cases r with
  | add | remove | update =>
    cases st with
    | none => cases hit
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record,endsAt] at go hit
      split at go
      · rename_i yes
        rw [ite_eq_left yes] at hit
        cases hit
        exact rank_before (g := g) (s := s) bound go
      · rename_i no
        rw [ite_eq_right no] at hit
        cases hit
  | deliver u c x =>
    cases st with
    | none => cases hit
    | some g =>
      change Sum.inl (g.deliver u c x).reply = _ at hit
      unfold Public.Group.deliver at hit
      split at hit
      · cases hit
      · split at hit
        · split at hit <;> cases hit
        · cases hit
  | create _ xs => cases st <;> cases xs <;> cases hit
  | _ => cases hit

theorem same (initial : I.initial = J.initial)
    (patch : ∀ u op t, 0 < op → op ≤ s.val → I.patch u op t = J.patch u op t)
    (nc : ∀ x, r ≠ .compromise x) (go : endsAt s (r.record (I.plain k st r)) = false) :
    I.plain k st r = J.plain k st r := by
  apply I.plain_eq J
  obtain ⟨st,used⟩ := st
  cases r with
  | compromise u => exact False.elim (nc u rfl)
  | create u xs =>
    cases st <;> cases xs <;> first | trivial | exact congrFun initial _
  | add u x =>
    cases st with
    | none => trivial
    | some => exact fun _ ↦ congrFun initial _
  | update u =>
    cases st with
    | none => trivial
    | some g =>
      intro yes
      simp only [Public.Inputs.plain,Public.Inputs.process,yes,↓reduceIte,Request.record,endsAt] at go
      have early := rank_before (g := g) (s := s) bound go
      exact patch _ _ _ early.1 early.2
  | _ => cases st <;> trivial

end Limited

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
