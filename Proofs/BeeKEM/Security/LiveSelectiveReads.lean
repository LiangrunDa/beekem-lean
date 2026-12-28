module

public import Proofs.BeeKEM.Security.LiveTaggedRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U : Type} {P : Suite} {n j i : Nat}

def ReadsOnly (use : U → Nat → Prop) :
    Strategy U (Controller.Reply n (Reply U P)) → Prop
  | .stop _ => True
  | .ask r next =>
    (∀ u c, r = .challenge u c → ¬ use u c →
      ∀ z w, next (.inr (some z)) = next (.inr (some w))) ∧
      ∀ y, ReadsOnly use (next y)

def Reads (use : U → Nat → Prop) (A : Game.Player U (Controller.Reply n (Reply U P))) : Prop :=
  ∀ y, ReadsOnly use (A y)

theorem ReadsOnly.all (a : Strategy U (Controller.Reply n (Reply U P))) :
    ReadsOnly (fun _ _ ↦ True) a := by
  induction a with
  | stop => trivial
  | ask r next ih => exact ⟨fun _ _ _ h ↦ (h trivial).elim, ih⟩

theorem Reads.all (A : Game.Player U (Controller.Reply n (Reply U P))) :
    Reads (fun _ _ ↦ True) A := fun y ↦ ReadsOnly.all (A y)

namespace Inputs

variable [DecidableEq U] (I : Inputs U P) (k : Nat)
    {s : State U P} {save : Transcript U → Transcript U} {use : U → Nat → Prop}

theorem script_active (out : Root U P → Bits n) (t : Nat → Bits n)
    {a : Strategy U (Controller.Reply n (Reply U P))}
    {v : Bits n} {f : Bits n → Transcript U} {z w : Bits n}
    (pos : 0 ∉ Cost.Path.Scope.visible s.1)
    (haveLog : Covered s.1 (Logged save)) (keep : KeepsLog save)
    (reads : ReadsOnly use a)
    (hit : ((I.script k s j save a).fill out).probe i t = some (v, f))
    (changed : f z ≠ f w) :
    ∃ u c, use u c ∧ ∀ b, Query.challenge u c (i+1) ∈ (f b).log ∧
      Query.update u (i+1) ∈ (f b).log := by
  induction a generalizing s j save with
  | stop => contradiction
  | ask r next ih =>
    rw [script] at hit
    rcases reading_probe out t r j _ _ hit with ⟨u, c, p, rfl, got, target, after⟩ | ⟨y, tail⟩
    · have enabled : use u c := by
        by_contra h
        apply changed
        rw [after z, after w, reads.1 u c rfl h z w]
      obtain ⟨positive, _⟩ := I.plain_lt k (s := s) (r := .challenge u c) pos got
      have op : p.op = i+1 := by omega
      have old := I.read_covered k (s := s) (r := .challenge u c) haveLog got
      obtain ⟨owner, idEq, _⟩ := address (s := s) (u := u) (c := c) (Sum.inr.inj got)
      let a := I.plain k s (.challenge u c)
      refine ⟨u, c, enabled, fun b ↦ ?_⟩
      obtain ⟨x, eq⟩ := I.script_range k out (ReadTree.cut i t) a.state (j+1)
        (fun x ↦ save (x.record (.challenge u c) a)) (next (.inr (some b)))
      rw [(after b).trans eq]
      constructor
      · apply keep
        rw [Transcript.record, List.mem_cons, Request.record]
        exact .inl (congrArg (Query.challenge u c) (op.symm.trans idEq))
      · rw [← owner, ← op]
        exact old _
    · exact ih y ((Cost.Path.Scope.plain_stable I k s r).1.positive pos)
        (I.logged_step k haveLog keep r) (keep.record _ _) (reads.2 y) tail

theorem tree_active {A : Game.Player U (Controller.Reply n (Reply U P))}
    (out : Root U P → Bits n) (t : Nat → Bits n)
    {v : Bits n} {f : Bits n → Transcript U} {z w : Bits n} (reads : Reads use A)
    (hit : ((I.tree A k).fill out).probe i t = some (v, f))
    (changed : f z ≠ f w) :
    ∃ u c, use u c ∧ ∀ b, Query.challenge u c (i+1) ∈ (f b).log ∧
      Query.update u (i+1) ∈ (f b).log :=
  I.script_active k out t (a := A (.inl (.ready I.initial))) (j := 0) (s := (none, ∅))
    (save := id) (Finset.notMem_empty _) (covered_none _) (fun _ _ ↦ id) (reads _) hit changed

end Inputs
end Proofs.BeeKEM.Security.Live.Public
