module

public import Proofs.BeeKEM.Security.SelectLevelsOnlineDriver

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

open Public (boundary)
open Cost.Exposed (AnswerTo)

namespace Driver

structure Match (a : Nat) (D E : Driver P n m) : Prop where
  initial : D.input.initial = E.input.initial
  compromise : D.input.compromise = E.input.compromise
  has : D.has = E.has
  patch : ∀ op, 0 < op → op < a → ∀ x b, D.input.patch x op b = E.input.patch x op b
  test : ∀ op, 0 < op → op < a → D.test op = E.test op
  output : ∀ p, p.op < a → D.output p = E.output p

variable {D E : Driver P n m} {a : Nat}

namespace Match

theorem reply_eq (eq : Match a D E) (k cut : Nat) (bits : Nat → Bits n)
    (s : Public.State (User m) P) (le : boundary s.1 ≤ a) (r : Request (User m)) :
    let f := D.input.plain k s r
    D.answer cut bits r f = E.answer cut bits r f := by
  have roots : Public.Covered s.1 (fun p ↦ p.op < a) := by
    intro g e i mem _
    rw [e] at le
    exact (lt_nextId mem).trans_le le
  simp only [answer,Varying.Meter.reply]
  cases hit : (D.input.plain k s r).reply with
  | inl => rfl
  | inr y =>
    cases y with
    | none => rfl
    | some p => simp only [eq.output p (D.input.read_covered k roots hit)]

def Same (D E : Driver P n m) (cut : Nat) (bits : Nat → Bits n) (r : Request (User m))
    (f g : Public.Frame (User m) P) : Prop :=
  f = g ∧ Gate.pass D.test r (D.answer cut bits r f) =
    Gate.pass E.test r (D.answer cut bits r f)

def Last (a : Nat) (r : Request (User m)) (f g : Public.Frame (User m) P) : Prop :=
  a < boundary f.state.1 ∧ a < boundary g.state.1 ∧
    Public.graph f.state = Public.graph g.state ∧ r.record f = r.record g

theorem update (eq : Match a D E) (k cut : Nat) (bits : Nat → Bits n)
    (s : Public.State (User m) P) (le : boundary s.1 ≤ a) (x : User m) :
    let f := D.input.plain k s (.update x)
    let g := E.input.plain k s (.update x)
    Same D E cut bits (.update x) f g ∨ Last a (.update x) f g := by
  rcases s with ⟨_ | g,used⟩
  · exact Or.inl ⟨rfl,rfl⟩
  change g.rank ≤ a at le
  by_cases ok : ((g.tree x).key x).isSome = true
  · rcases lt_or_eq_of_le le with early | now
    · left
      have pos : 0 < g.rank := Nat.succ_pos _
      constructor
      · exact D.input.plain_eq E.input (r := .update x) (fun _ ↦ eq.patch _ pos early _ _)
      · simp only [Public.Inputs.plain,Public.Inputs.process,ok,ite_true,answer,
          Varying.Meter.reply,Public.Group.issue,Public.Group.entry,Public.Group.publish,
          Public.Group.network,Gate.pass,Gate.inspect,eq.test _ pos early]
    · subst a
      right
      simp only [Public.Inputs.plain,Public.Inputs.process,ok,ite_true,Last,Public.Group.issue_rank]
      exact ⟨Nat.lt_succ_self _,Nat.lt_succ_self _,rfl,rfl⟩
  left
  simp only [Public.Inputs.plain,Public.Inputs.process,ite_eq_right ok]
  exact ⟨rfl,rfl⟩

theorem once (eq : Match a D E) (k cut : Nat) (bits : Nat → Bits n)
    (s : Public.State (User m) P) (le : boundary s.1 ≤ a) (r : Request (User m)) :
    let f := D.input.plain k s r
    let g := E.input.plain k s r
    Same D E cut bits r f g ∨ Last a r f g := by
  cases r with
  | update x => exact eq.update k cut bits s le x
  | compromise x =>
    refine Or.inl ⟨D.input.plain_eq E.input ?_,rfl⟩
    simp only [Public.Inputs.Needs,Public.Inputs.retained,eq.compromise,eq.initial]
  | create x xs =>
    refine Or.inl ⟨D.input.plain_eq E.input ?_,rfl⟩
    cases s.1 <;> cases xs <;> simp [Public.Inputs.Needs,eq.initial]
  | add x y =>
    refine Or.inl ⟨D.input.plain_eq E.input ?_,rfl⟩
    cases s.1 <;> simp [Public.Inputs.Needs,eq.initial]
  | _ =>
    refine Or.inl ⟨D.input.plain_eq E.input ?_,rfl⟩
    cases s.1 <;> trivial

end Match
end Driver

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
