module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineTail
public import Proofs.BeeKEM.Security.LiveGuardApproval

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

open Public (boundary)

abbrev GroupAt (m : Nat) (P : Suite) := Option (Public.Group (User m) P)

def graph (s : GroupAt m P) : DAG := Public.graph (s,∅)

def Regular : GroupAt m P → Prop
  | none => True
  | some g => 0 ∉ g.seen ∧ ∀ j, j ∉ g.seen → g.net.dag.past j = ∅

variable {s u : GroupAt m P} {e : Option (Entry m)}

theorem Regular.clean (reg : Regular s) (j : Nat) : 0 ∉ (graph s).past j := by
  cases s with
  | none => exact Finset.notMem_empty _
  | some g =>
    change 0 ∉ g.net.dag.past j
    by_cases mem : j ∈ g.seen
    · exact fun bad ↦ reg.1 (g.closed _ mem bad)
    rw [reg.2 _ mem]
    exact Finset.notMem_empty _

structure Move (s u : GroupAt m P) (e : Option (Entry m)) : Prop where
  reg : Regular u
  past : ∀ j < boundary s, (graph u).past j = (graph s).past j
  number : (boundary u = boundary s ∧ ∀ z, e = some z → z.1 = 0) ∨
    (boundary u = boundary s + 1 ∧ ∃ z, e = some (boundary s,z))

namespace Move

theorem stay (reg : Regular s) (empty : ∀ z, e = some z → z.1 = 0) : Move s s e :=
  ⟨reg,fun _ _ ↦ rfl,Or.inl ⟨rfl,empty⟩⟩

theorem issue (g : Public.Group (User m) P) (reg : Regular (some g)) (x : User m)
    (msg : Message (User m) P) (z : Roster.Event (User m)) :
    Move (some g) (g.issue x msg).state (some (g.rank,z)) := by
  refine ⟨?_,?_,Or.inr ⟨g.issue_rank x msg,z,rfl⟩⟩
  · change 0 ∉ insert g.rank g.seen ∧ ∀ j, j ∉ insert g.rank g.seen →
      parents g.net.dag g.seen (g.inbox x) j = ∅
    have pos : 0 < g.rank := Nat.succ_pos _
    refine ⟨fun bad ↦ (Finset.mem_insert.mp bad).elim pos.ne reg.1,?_⟩
    intro j fresh
    have h := not_or.mp (mt Finset.mem_insert.mpr fresh)
    exact (ite_eq_right h.1).trans (ite_eq_right h.2)
  · intro j lt
    change parents g.net.dag g.seen (g.inbox x) j = g.net.dag.past j
    by_cases mem : j ∈ g.seen
    · exact parents_old _ _ mem
    rw [parents,ite_eq_right (show j ≠ nextId g.seen from lt.ne),ite_eq_right mem,reg.2 _ mem]

theorem deliver (g : Public.Group (User m) P) (reg : Regular (some g)) (x : User m)
    (c : Nat) (y : User m) : Move (some g) (g.deliver x c y).state none := by
  refine ⟨?_,?_,Or.inl ⟨g.deliver_rank x c y,fun _ he ↦ nomatch he⟩⟩
  · unfold Public.Group.deliver
    split
    · exact reg
    split
    · split <;> exact reg
    exact reg
  · intro j _
    unfold Public.Group.deliver
    split
    · rfl
    split
    · split <;> rfl
    rfl

theorem lower (mv : Move s u e) (z : Entry m) (eq : e = some z) :
    z.1 = 0 ∨ boundary s ≤ z.1 := by
  rcases mv.number with ⟨_,no⟩ | ⟨_,x,hx⟩
  · exact Or.inl (no z eq)
  rw [← Option.some.inj (hx.symm.trans eq)]
  exact Or.inr le_rfl

theorem upper (mv : Move s u e) (z : Entry m) (eq : e = some z) :
    z.1 ≤ boundary s := by
  rcases mv.number with ⟨_,no⟩ | ⟨_,x,hx⟩
  · rw [no z eq]; exact Nat.zero_le _
  rw [← Option.some.inj (hx.symm.trans eq)]

theorem hit (mv : Move s u e) {a : Nat} (lo : boundary s ≤ a) (hi : a < boundary u) :
    ∃ z, e = some (a,z) := by
  rcases mv.number with ⟨stay,_⟩ | ⟨step,next⟩
  · omega
  have eq : a = boundary s := by omega
  rwa [eq]

theorem plain (I : Public.Inputs (User m) P) (k : Nat) (s : Public.State (User m) P)
    (reg : Regular s.1) (r : Request (User m)) :
    Move s.1 (I.plain k s r).state.1 (Roster.item (r.record (I.plain k s r))) := by
  rcases s with ⟨s,used⟩
  cases r with
  | challenge | reveal | compromise =>
    exact stay reg (fun _ he ↦ nomatch he)
  | create x xs =>
    cases s with
    | some g => cases xs <;> exact stay reg (fun _ he ↦ nomatch he)
    | none =>
      cases xs with
      | nil => exact ⟨⟨Finset.notMem_empty _,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl,
          Or.inl ⟨rfl,fun _ he ↦ nomatch he⟩⟩
      | cons => exact stay reg (fun _ he ↦ nomatch he)
  | deliver x c y =>
    cases s with
    | some g => exact deliver g reg x c y
    | none => exact stay reg (fun _ he ↦ nomatch he)
  | add | remove | update =>
    cases s with
    | none =>
      apply stay reg
      simp [Public.Inputs.plain,Public.Inputs.process,Public.denied,Request.record,Roster.item]
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record,Roster.item]
      split
      · exact issue g reg _ _ _
      · apply stay reg
        simp [Public.denied]

end Move

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
