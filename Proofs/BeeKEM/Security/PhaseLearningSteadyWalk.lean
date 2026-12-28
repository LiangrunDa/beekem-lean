module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open Wide.Select.Common.Pack

namespace Journal

variable {U : Type} {P : Suite}

def keep (r : Query U) : Bool :=
  match r with
  | .deliver .. => true
  | _ => decide (0 < issued r)

def key (qs : List (Query U)) := qs.filter keep

theorem keep_of_pos {r : Query U} (hit : 0 < issued r) : keep r = true := by
  cases r <;> first | rfl | exact decide_eq_true hit

theorem trim_dag {s : Syntax.State U} (ok : Canonical s) :
    Syntax.dag (trim s) = Syntax.dag s := by
  rcases ok with hot | rfl | ⟨_,rfl⟩
  · rw [trim,ite_eq_left hot]
  · rfl
  · rfl

theorem rank (s : Public.State U P) : Public.boundary (Syntax.state s) = Public.boundary s.1 := by
  rcases s with ⟨_ | _,_⟩ <;> rfl

structure Ready (s : Public.State U P) : Prop where
  canonical : Canonical (Syntax.state s)
  all : ∀ i, 0 < i → i < Public.boundary s.1 → i ∈ Journey.seen s

theorem begin_state : Ready (P := P) (U := U) (none,∅) :=
  ⟨.inr (.inl rfl),fun _ lo hi ↦ (hi.not_ge lo).elim⟩

variable [DecidableEq U]

theorem silent (s : Syntax.State U) (r : Request U)
    (no : keep (r.record (Syntax.step s r)) = false) :
    trim (Syntax.step s r).state = trim s := by
  cases r with
  | create _ xs => cases s <;> cases xs <;> rfl
  | deliver => contradiction
  | add | remove | update =>
    cases s with
    | none => rfl
    | some g =>
      have rank_pos : 0 < g.rank := Nat.succ_pos _
      simp only [Syntax.step,Syntax.ordinary] at no ⊢
      split at no
      · simp [Request.record,keep,issued,Syntax.result,Public.Group.issue,rank_pos] at no
      rename_i off
      rw [ite_eq_right off]
      rfl
  | _ => rfl

variable (I : Public.Inputs U P) (k : Nat) {s : Public.State U P}
    (ok : Ready s) (r : Request U)

theorem rising (s : Public.State U P) (r : Request U) :
    Public.boundary s.1 ≤ Public.boundary (I.plain k s r).state.1 := by
  rcases issued_plain I k s r with ⟨_,same⟩ | ⟨_,more⟩ <;> omega

include ok

theorem forward :
    let a := I.plain k s r
    Ready a.state ∧ read (trim (Syntax.state s)) (r.record a) = trim (Syntax.state a.state) := by
  have grow : Public.boundary (Syntax.state s) ≤
      Public.boundary (Syntax.step (Syntax.state s) r).state := by
    rw [Syntax.next I k,rank,rank]
    exact rising I k s r
  have step := next ok.canonical r grow
  dsimp only at step ⊢
  rw [Syntax.record I k,Syntax.next I k] at step
  refine ⟨⟨step.1,?_⟩,step.2⟩
  intro i pos hi
  have changes := Journey.preserves I k s r
  by_cases early : i < Public.boundary s.1
  · exact (changes.1 i (ok.all i pos early)).1
  have num : i = issued (r.record (I.plain k s r)) := by
    rcases issued_plain I k s r with ⟨_,same⟩ | ⟨_,more⟩ <;> omega
  subst i
  exact changes.2 pos

theorem fold_step (tail : List (Query U)) :
    let a := I.plain k s r
    (key (r.record a :: tail)).foldl read (trim (Syntax.state s)) =
      (key tail).foldl read (trim (Syntax.state a.state)) := by
  dsimp only
  rw [key,List.filter_cons]
  split
  · rw [List.foldl_cons,(forward I k ok r).2]
    rfl
  rename_i off
  have absent := Bool.eq_false_iff.mpr off
  rw [← Syntax.record I k] at absent
  have same := silent _ _ absent
  rw [Syntax.next I k] at same
  rw [same]
  rfl

end Journal

end Proofs.BeeKEM.Security.Live.Phase.Learning
