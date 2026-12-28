module

public import Proofs.BeeKEM.Security.PhaseTrafficPermit
public import Proofs.BeeKEM.Security.RawIdentity
public import Proofs.BeeKEM.Security.CommonPackSyntaxRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open Wide.Select.Common.Pack

variable {pre post front back : List (Query (User m))} {r : Query (User m)}

open SingleChallenge IdealSecret
open Opening.PublicRule (Agrees preserves)
variable {P : Suite} {Ω : Type} {n : Nat}

theorem Follows.replay {a : Strategy (User m) (Syntax.Response (User m) P n)}
    (I : Public.Inputs (User m) P) (out : Public.Root (User m) P → Bits n)
    (p : ReadTree.Policy (Bits n)) (k : Nat) (z : Public.State (User m) P)
    (j : Nat) (save : Transcript (User m) → Transcript (User m))
    (h : Follows (Syntax.state z) pre a) :
    ∃ t, Agrees (Syntax.state z) t.dag ∧ Steps t.dag pre t.log ∧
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

theorem Allowed.steps (ok : Allowed A) :
    let t := (D.derived f).game.run A k w ω
    Steps t.dag [] t.log := by
  change Steps (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).dag []
    (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).log
  rw [D.derived_tree]
  obtain ⟨t,_,h,eq⟩ := Follows.replay (a := A (.inl (.ready (D.publicInputs ω.1).initial)))
    (D.publicInputs ω.1) (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
    k (none,∅) 0 id (ok (D.initial ω.1))
  rw [Public.Inputs.tree,eq]
  exact h

theorem Allowed.scheduled (ok : Allowed A) :
    let t := (D.derived f).game.run A k w ω
    Scheduled t.dag t.log :=
  (ok.steps D f k w ω).scheduled (real_log_derived D k ω w A f)
    (Opening.chronology D f A k w ω) (ordered D f A k w ω)

theorem Allowed.duties (ok : Allowed A) (pos : 0 < k) :
    let t := (D.derived f).game.run A k w ω
    BeePred t.dag k t.log → Checkpoint t.log (i.val+1) → Duties t.dag t.log k i :=
  fun safe point ↦ (ok.scheduled D f k w ω _ point).duties (real_log_derived D k ω w A f)
    safe pos point

theorem Allowed.common (ok : Allowed A) (q : Nat) (use : Common.Access m) :
    let t := (D.derived f).game.run A k w ω
    BeePred t.dag k t.log → Common.clear q use k t = true :=
  fun safe ↦ (ok.scheduled D f k w ω).common (real_log_derived D k ω w A f).toEntryLog safe q use

theorem Allowed.lottery (ok : Allowed A) (q : Nat) :
    let t := (D.derived f).game.run A k w ω
    BeePred t.dag k t.log → Lottery.clear q k t = true :=
  fun safe ↦ (ok.scheduled D f k w ω).lottery (real_log_derived D k ω w A f).toEntryLog safe q

theorem Allowed.original (ok : Allowed A) :
    let t := D.controller.source.game.run A k w ω
    Scheduled t.dag t.log := by
  rw [← D.original_run]
  exact ok.scheduled D _ k w ω

theorem Allowed.original_duties (ok : Allowed A) (pos : 0 < k) :
    let t := D.controller.source.game.run A k w ω
    BeePred t.dag k t.log → Checkpoint t.log (i.val+1) → Duties t.dag t.log k i := by
  rw [← D.original_run]
  exact ok.duties D _ k w ω pos

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
