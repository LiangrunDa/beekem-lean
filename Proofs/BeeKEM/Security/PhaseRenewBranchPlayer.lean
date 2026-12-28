module

public import Proofs.BeeKEM.Security.PhaseRenewBranchCheck
public import Proofs.BeeKEM.Security.CommonPackSyntaxRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

namespace BranchRule

variable {R : Policy m} {pre post tail : List (Query (User m))}
  {c v : Nat} {r : Query (User m)}

open SingleChallenge IdealSecret
open Opening.PublicRule (Agrees preserves)
variable {P : Suite} {Ω T : Type} {n : Nat} {st : Syntax.State (User m)}

def Follows (R : Policy m) (st : Syntax.State (User m)) (pre : List (Query (User m))) :
    Strategy (User m) T → Prop
  | .stop _ => True
  | .ask r next =>
    let a := Syntax.step st r
    permit R (Syntax.dag a.state) pre (r.record a) = true ∧
      ∀ y, Follows R a.state (pre ++ [r.record a]) (next y)

def Allowed (R : Policy m) (A : Wide.Player P n m) : Prop :=
  ∀ initial, Follows R none [] (A (.inl (.ready initial)))

theorem follows_of_check {b : Syntax.Branch (User m)} {a : Strategy (User m) T}
    (h : check R st pre b = true) (path : b.Allows a) : Follows R st pre a := by
  induction b generalizing a st pre with
  | stop =>
    cases a with
    | ask => contradiction
    | stop => trivial
  | ask r n next ih =>
    cases a with
    | stop => contradiction
    | ask s go =>
      rw [Syntax.Branch.Allows] at path
      obtain ⟨rfl,allowed⟩ := path
      rw [check,Bool.and_eq_true,List.all_eq_true] at h
      refine ⟨h.1,fun y ↦ ?_⟩
      obtain ⟨i,hit⟩ := allowed y
      exact ih i (h.2 i (List.mem_finRange i)) hit

theorem allowed_of_verify {F : Syntax.Form (User m)} {A : Wide.Player P n m}
    (h : verify R F = true) (play : F.Allows A) : Allowed R A := by
  rw [verify,List.all_eq_true] at h
  intro initial
  obtain ⟨i,ok⟩ := play (.inl (.ready initial))
  exact follows_of_check (h i (List.mem_finRange i)) ok

theorem Follows.replay {a : Strategy (User m) (Syntax.Response (User m) P n)}
    (I : Public.Inputs (User m) P) (out : Public.Root (User m) P → Bits n)
    (p : ReadTree.Policy (Bits n)) (k : Nat) (z : Public.State (User m) P)
    (j : Nat) (save : Transcript (User m) → Transcript (User m))
    (h : Follows R (Syntax.state z) pre a) :
    ∃ t, Agrees (Syntax.state z) t.dag ∧ Steps R t.dag pre t.log ∧
      ((I.script k z j save a).fill out).eval p = save t := by
  induction a generalizing z j pre save with
  | stop b =>
    refine ⟨⟨Public.graph z,[],b,false⟩,?_,?_,rfl⟩
    · change Agrees (Syntax.state z) (Public.graph z)
      rw [← Syntax.dag_project z]
      exact fun _ _ ↦ rfl
    intro left r right eq
    simp at eq
  | ask r next ih =>
    rw [Public.Inputs.script]
    dsimp only
    obtain ⟨y,eq⟩ := Syntax.reading_branch out p r j (I.plain k z r)
      (fun y ↦ I.script k (I.plain k z r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k z r))) (next y))
    have more := h.2 y
    rw [Syntax.next I k] at more
    obtain ⟨t,stable,rule,step⟩ := ih y (I.plain k z r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k z r))) more
    rw [← Syntax.next I k r z] at stable
    refine ⟨t.record r (Syntax.step (Syntax.state z) r),(preserves _ _).back stable,
      cons.mpr ⟨(current r stable).mp h.1,rule⟩,?_⟩
    rw [Syntax.actual_record I k]
    exact eq.trans step

variable {A : Wide.Player P n m} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem Allowed.localRule (ok : Allowed R A) :
    let t := (D.derived f).game.run A k w ω
    LocalRule R t.dag t.log := by
  change LocalRule R (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).dag
    (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).log
  rw [D.derived_tree]
  obtain ⟨t,_,h,eq⟩ := Follows.replay (a := A (.inl (.ready (D.publicInputs ω.1).initial)))
    (D.publicInputs ω.1) (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
    k (none,∅) 0 id (ok (D.initial ω.1))
  rw [Public.Inputs.tree,eq]
  exact h

theorem Allowed.trace (ok : Allowed R A) :
    let t := (D.derived f).game.run A k w ω
    Trace R t.dag t.log :=
  (ok.localRule D f k w ω).trace (serial_derived D f A k w ω)
    (Opening.chronology D f A k w ω) (Timing.actual_derived D k ω w A f)

end BranchRule

end Renew
end Proofs.BeeKEM.Security.Live.Phase
