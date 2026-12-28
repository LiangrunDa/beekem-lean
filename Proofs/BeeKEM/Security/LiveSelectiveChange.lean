module

public import Proofs.BeeKEM.Security.LiveDerivedTree
public import Proofs.BeeKEM.Security.LiveSelectiveReads

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat}
    {use : U → Nat → Prop}

def Used (use : U → Nat → Prop) (v w : Transcript U) : Prop :=
  ∃ u c i, use u c ∧ Query.challenge u c i ∈ v.log ∧ Query.update u i ∈ v.log ∧
    Query.challenge u c i ∈ w.log ∧ Query.update u i ∈ w.log

variable (out : Root U P → Bits n) (t : Nat → Bits n) (b d : Nat → Bool)

theorem response_change (j : Nat) (r : Request U) (a : Frame U P)
    {next : Controller.Reply n (Reply U P) → Strategy U (Controller.Reply n (Reply U P))}
    (reads : ReadsOnly use (.ask r next))
    (different : next (responseAt out t b j r a) ≠ next (responseAt out t d j r a)) :
    ∃ u c p, r = .challenge u c ∧ a.reply = .inr (some p) ∧ use u c := by
  cases h : a.reply with
  | inl => exact (different (by simp [responseAt,h])).elim
  | inr y =>
    cases y with
    | none => exact (different (by simp [responseAt,h])).elim
    | some p =>
      cases r with
      | challenge u c =>
        refine ⟨u,c,p,rfl,rfl,?_⟩
        by_contra off
        apply different
        simp only [responseAt,h,Sum.map_inr,Option.map_some]
        exact reads.1 u c rfl off _ _
      | _ => exact (different (by simp [responseAt,h])).elim

namespace Inputs

variable [DecidableEq U] (I : Inputs U P) (k : Nat)
    {s : State U P} {save : Transcript U → Transcript U} {j : Nat}

theorem script_change
    {a : Strategy U (Controller.Reply n (Reply U P))}
    (pos : 0 ∉ Cost.Path.Scope.visible s.1)
    (haveLog : Covered s.1 (Logged save)) (keep : KeepsLog save)
    (reads : ReadsOnly use a) :
    let run := fun w ↦ ((I.script k s j save a).fill out).eval (Controller.schedule w t)
    run b ≠ run d → Used use (run b) (run d) := by
  induction a generalizing s j save with
  | stop => exact fun diff ↦ (diff rfl).elim
  | ask r next ih =>
    simp only [script,reading_eval]
    intro diff
    by_cases same : next (responseAt out t b j r (I.plain k s r)) =
        next (responseAt out t d j r (I.plain k s r))
    · rw [← same] at diff ⊢
      exact ih _ ((Cost.Path.Scope.plain_stable I k s r).1.positive pos)
        (I.logged_step k haveLog keep r) (keep.record _ _) (reads.2 _) diff
    obtain ⟨u,c,p,rfl,got,enabled⟩ := response_change out t b d j r _ reads same
    have old := I.read_covered k (s := s) (r := .challenge u c) haveLog got
    obtain ⟨owner,idEq,_⟩ := address (s := s) (u := u) (c := c) (Sum.inr.inj got)
    let x := I.plain k s (.challenge u c)
    have seen (w : Nat → Bool) :
        let v := ((I.script k x.state (j+1) (fun y ↦ save (y.record (.challenge u c) x))
          (next (responseAt out t w j (.challenge u c) x))).fill out).eval (Controller.schedule w t)
        Query.challenge u c p.op ∈ v.log ∧ Query.update u p.op ∈ v.log := by
      obtain ⟨y,eq⟩ := I.script_range k out (Controller.schedule w t) x.state (j+1)
        (fun y ↦ save (y.record (.challenge u c) x)) (next (responseAt out t w j (.challenge u c) x))
      dsimp only
      rw [eq]
      constructor
      · apply keep
        rw [Transcript.record,List.mem_cons,Request.record]
        exact Or.inl (congrArg (Query.challenge u c) idEq)
      · rw [← owner]
        exact old _
    exact ⟨u,c,p.op,enabled,(seen b).1,(seen b).2,seen d⟩

end Inputs

end Proofs.BeeKEM.Security.Live.Public
