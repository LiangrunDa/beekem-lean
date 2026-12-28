module

public import Proofs.BeeKEM.Security.WideExportFresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U T : Type} {P : Suite} {n k j i : Nat}

def Logged (save : Transcript U → Transcript U) (p : Root U P) : Prop :=
  ∀ t, Query.update p.author p.op ∈ (save t).log

def KeepsLog (save : Transcript U → Transcript U) : Prop :=
  ∀ t q, q ∈ t.log → q ∈ (save t).log

theorem KeepsLog.record {save : Transcript U → Transcript U} (h : KeepsLog save)
    (r : Request U) (a : Frame U P) : KeepsLog (fun t ↦ save (t.record r a)) :=
  fun _ q mem ↦ h _ q (List.mem_cons_of_mem _ mem)

theorem reading_range (out : Root U P → Bits n) (pol : ReadTree.Policy (Bits n))
    (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T) :
    ∃ y, ((reading r j a go).fill out).eval pol = ((go y).fill out).eval pol := by
  cases eq : a.reply with
  | inl y => exact ⟨.inl y, by simp [reading, eq]⟩
  | inr v =>
    cases v with
    | none => exact ⟨.inr none, by simp [reading, eq]⟩
    | some p =>
      cases r with
      | challenge u c =>
        exact ⟨.inr (some (pol (p.op-1) j (out p))), by
          simp [reading, eq, Program.fill, ReadTree.eval]⟩
      | _ => exact ⟨.inr (some (out p)), by simp [reading, eq, Program.fill, ReadTree.eval]⟩

theorem reading_probe (out : Root U P → Bits n) (t : Nat → Bits n)
    (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T)
    {v : Bits n} {f : Bits n → T}
    (hit : ((reading r j a go).fill out).probe i t = some (v, f)) :
    (∃ u c p, r = .challenge u c ∧ a.reply = .inr (some p) ∧ p.op - 1 = i ∧
      ∀ z, f z = ((go (.inr (some z))).fill out).eval (ReadTree.cut i t)) ∨
    (∃ y, ((go y).fill out).probe i t = some (v, f)) := by
  cases eq : a.reply with
  | inl y => exact .inr ⟨.inl y, by simpa [reading, eq] using hit⟩
  | inr reply =>
    cases reply with
    | none => exact .inr ⟨.inr none, by simpa [reading, eq] using hit⟩
    | some p =>
      cases r with
      | challenge u c =>
        by_cases yes : p.op - 1 = i
        · simp only [reading, eq, Program.fill, ReadTree.probe, ite_eq_left yes,
            Option.some.injEq, Prod.mk.injEq] at hit
          exact .inl ⟨u, c, p, rfl, rfl, yes, fun z ↦ congrFun hit.2.symm z⟩
        · exact .inr ⟨.inr (some (ReadTree.cut i t (p.op-1) j (out p))), by
            simpa [reading, eq, Program.fill, ReadTree.probe, yes] using hit⟩
      | _ =>
        right
        refine ⟨.inr (some (out p)), ?_⟩
        simp only [reading, eq, Program.fill, ReadTree.probe] at hit
        split at hit
        · contradiction
        · exact hit

namespace Inputs

variable [DecidableEq U] (I : Inputs U P) (k : Nat)
    {s : State U P} {save : Transcript U → Transcript U}

theorem logged_step (haveLog : Covered s.1 (Logged save)) (keep : KeepsLog save) (r : Request U) :
    Covered (I.plain k s r).state.1 (Logged (fun t ↦ save (t.record r (I.plain k s r)))) := by
  have old : Covered s.1 (Logged (fun t ↦ save (t.record r (I.plain k s r)))) :=
    fun g hg e he up _ ↦ haveLog g hg e he up _
  cases r with
  | compromise => exact old
  | update u =>
    apply I.plain_covered k old
    cases hs : s.1 with
    | none => trivial
    | some g =>
      intro yes t
      apply keep
      have op : (I.plain k s (.update u)).op = g.rank := by
        simp [plain, hs, process, yes, Group.issue]
      rw [Transcript.record, List.mem_cons, Request.record, op]
      exact .inl rfl
  | _ => exact I.plain_covered k old (by cases s.1 <;> trivial)

theorem script_range (out : Root U P → Bits n) (pol : ReadTree.Policy (Bits n))
    (s : State U P) (j : Nat) (save : Transcript U → T)
    (a : Strategy U (Controller.Reply n (Reply U P))) :
    ∃ t, ((I.script k s j save a).fill out).eval pol = save t := by
  induction a generalizing s j save with
  | stop b => exact ⟨⟨graph s, [], b, false⟩, rfl⟩
  | ask r next ih =>
    rw [script]
    obtain ⟨y, eq⟩ := reading_range out pol r j (I.plain k s r)
      (fun y ↦ I.script k (I.plain k s r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k s r))) (next y))
    rw [eq]
    obtain ⟨t, ht⟩ := ih y (I.plain k s r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k s r)))
    exact ⟨_, ht⟩

theorem script_probe (out : Root U P → Bits n) (t : Nat → Bits n)
    {a : Strategy U (Controller.Reply n (Reply U P))}
    {v : Bits n} {f : Bits n → Transcript U}
    (pos : 0 ∉ Cost.Path.Scope.visible s.1)
    (haveLog : Covered s.1 (Logged save)) (keep : KeepsLog save)
    (hit : ((I.script k s j save a).fill out).probe i t = some (v, f)) :
    ∃ u c, ∀ z, Query.challenge u c (i+1) ∈ (f z).log ∧
      Query.update u (i+1) ∈ (f z).log := by
  induction a generalizing s j save with
  | stop => contradiction
  | ask r next ih =>
    rw [script] at hit
    rcases reading_probe out t r j _ _ hit with ⟨u, c, p, rfl, got, target, after⟩ | ⟨y, tail⟩
    · obtain ⟨positive, _⟩ := I.plain_lt k (s := s) (r := .challenge u c) pos got
      have op : p.op = i+1 := by omega
      have old := I.read_covered k (s := s) (r := .challenge u c) haveLog got
      obtain ⟨owner, idEq, _⟩ := address (s := s) (u := u) (c := c) (Sum.inr.inj got)
      let a := I.plain k s (.challenge u c)
      refine ⟨u, c, fun z ↦ ?_⟩
      obtain ⟨b, eq⟩ := I.script_range k out (ReadTree.cut i t) a.state (j+1)
        (fun b ↦ save (b.record (.challenge u c) a)) (next (.inr (some z)))
      rw [(after z).trans eq]
      constructor
      · apply keep
        rw [Transcript.record, List.mem_cons, Request.record]
        exact .inl (congrArg (Query.challenge u c) (op.symm.trans idEq))
      · rw [← owner, ← op]
        exact old _
    · exact ih y ((Cost.Path.Scope.plain_stable I k s r).1.positive pos)
        (I.logged_step k haveLog keep r) (keep.record _ _) tail

theorem tree_probe (A : Game.Player U (Controller.Reply n (Reply U P)))
    (out : Root U P → Bits n) (t : Nat → Bits n)
    {v : Bits n} {f : Bits n → Transcript U}
    (hit : ((I.tree A k).fill out).probe i t = some (v, f)) :
    ∃ u c, ∀ z, Query.challenge u c (i+1) ∈ (f z).log ∧ Query.update u (i+1) ∈ (f z).log :=
  I.script_probe k out t (a := A (.inl (.ready I.initial))) (j := 0) (s := (none, ∅))
    (save := id) (Finset.notMem_empty _) (covered_none _) (fun _ _ ↦ id) hit

theorem tree_changed (A : Game.Player U (Controller.Reply n (Reply U P)))
    (out : Root U P → Bits n) (i : Nat) (t : Nat → Bits n)
    (neq : ((I.tree A k).fill out).eval (ReadTree.cut i t) ≠
      ((I.tree A k).fill out).eval (ReadTree.cut (i+1) t)) :
    ∃ u c, ∀ b : Bool,
      let r := ((I.tree A k).fill out).eval (ReadTree.cut (if b then i else i+1) t)
      Query.challenge u c (i+1) ∈ r.log ∧ Query.update u (i+1) ∈ r.log := by
  have spec := (I.tree_once A k out).probe_spec i t
  cases found : ((I.tree A k).fill out).probe i t with
  | none =>
    rw [found] at spec
    exact (neq spec).elim
  | some pair =>
    obtain ⟨v, f⟩ := pair
    obtain ⟨u, c, all⟩ := I.tree_probe k A out t found
    rw [found] at spec
    refine ⟨u, c, fun b ↦ ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, spec.2]
      exact all _
    · simp only [↓reduceIte, spec.1]
      exact all _

end Inputs
end Proofs.BeeKEM.Security.Live.Public

namespace Proofs.BeeKEM.Security.Live.Data

open IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat} [DecidableEq U]
    (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (A : Game.Player U (Controller.Reply n (Reply U P)))
    (x : Ω) (i : Nat) (t : Nat → Bits n)

theorem derived_probe {v : Bits n} {go : Bits n → Transcript U}
    (hit : (D.derivedView f (fun _ ↦ A) k x).probe i t = some (v, go)) :
    ∃ u c, ∀ z, Query.challenge u c (i+1) ∈ (go z).log ∧ Query.update u (i+1) ∈ (go z).log :=
  (D.publicInputs x).tree_probe k A (fun p ↦ f x p.op (D.rootOutput x p)) t hit

theorem derived_changed_both
    (neq : (D.derivedView f (fun _ ↦ A) k x).eval (ReadTree.cut i t) ≠
      (D.derivedView f (fun _ ↦ A) k x).eval (ReadTree.cut (i+1) t)) :
    ∃ u c, ∀ b : Bool,
      let r := (D.derivedView f (fun _ ↦ A) k x).eval (ReadTree.cut (if b then i else i+1) t)
      Query.challenge u c (i+1) ∈ r.log ∧ Query.update u (i+1) ∈ r.log :=
  (D.publicInputs x).tree_changed k A (fun p ↦ f x p.op (D.rootOutput x p)) i t neq

theorem derived_changed
    (neq : (D.derivedView f (fun _ ↦ A) k x).eval (ReadTree.cut i t) ≠
      (D.derivedView f (fun _ ↦ A) k x).eval (ReadTree.cut (i+1) t)) (b : Bool) :
    let r := (D.derivedView f (fun _ ↦ A) k x).eval (ReadTree.cut (if b then i else i+1) t)
    ∃ u c, Query.challenge u c (i+1) ∈ r.log ∧ IsUpdate r.log (i+1) := by
  obtain ⟨u, c, present⟩ := D.derived_changed_both f k A x i t neq
  exact ⟨u, c, (present b).1, u, (present b).2⟩

end Proofs.BeeKEM.Security.Live.Data
