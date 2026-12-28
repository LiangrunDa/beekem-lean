module

public import Proofs.BeeKEM.Security.CostPublicReplay
public import Proofs.BeeKEM.Security.ConcurrentPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Path.Scope

open Live IdealSecret

variable {U T : Type} [DecidableEq U] {P : Suite} {n : Nat}
    {g : Public.Group U P} {u v : U} {c d e : Nat}

def visible (s : Option (Public.Group U P)) : View := s.elim ∅ Public.Group.seen

def index (s : Option (Public.Group U P)) (u : U) (c : Nat) :=
  s.bind fun g ↦ g.index u c

theorem indexed (h : g.index u c = some e) :
    g.base u < c ∧ (g.sent u)[c - g.base u - 1]? = some e := by
  simpa [Public.Group.index] using h

theorem author (h : g.index u c = some e) : g.author e = u := by
  have mem := List.mem_of_getElem? (indexed h).2
  simp [Public.Group.sent] at mem
  exact mem.2

theorem unique (h : g.index u c = some e) (h' : g.index v d = some e) :
    (u,c) = (v,d) := by
  have eq := (author h).symm.trans (author h')
  subst v
  obtain ⟨hc, h₁⟩ := indexed h
  obtain ⟨hd, h₂⟩ := indexed h'
  obtain ⟨_, left⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨_, right⟩ := List.getElem?_eq_some_iff.mp h₂
  have nd : (g.sent u).Nodup := List.nodup_reverse.mpr (Finset.sort_nodup _ _)
  have := nd.getElem_inj_iff.mp (left.trans right.symm)
  exact congrArg (Prod.mk u) (by omega)

theorem sent_publish (g : Public.Group U P) (u v : U) (m : Message U P) :
    (g.publish v m).sent u = if u = v then g.sent u ++ [g.rank] else g.sent u := by
  let old := g.seen.filter (fun i ↦ g.author i = u)
  have eq : ((g.publish v m).seen.filter fun i ↦ (g.publish v m).author i = u) =
      if u = v then insert g.rank old else old := by
    ext i
    rw [Finset.mem_filter]
    have fresh : g.rank ∉ g.seen := nextId_fresh _
    by_cases hi : i = g.rank
    · subst i
      by_cases same : u = v
      · simp [Public.Group.publish, same]
      · simp [Public.Group.publish, same, Ne.symm same, fresh, old]
    · split <;> simp [Public.Group.publish, hi, old]
  rw [Public.Group.sent, eq]
  split
  · have lt : ∀ i ∈ old, g.rank ≥ i :=
      fun _ hi ↦ (lt_nextId (Finset.mem_filter.mp hi).1).le
    have fresh : g.rank ∉ old :=
      fun hi ↦ nextId_fresh _ (Finset.mem_filter.mp hi).1
    rw [Finset.sort_insert _ lt fresh, List.reverse_cons]
    rfl
  · rfl

theorem stable (h : g.index u c = some e) (v : U) (m : Message U P) :
    (g.publish v m).index u c = some e := by
  obtain ⟨lt, found⟩ := indexed h
  have len := (List.getElem?_eq_some_iff.mp found).choose
  rw [Public.Group.index, show (g.publish v m).base u = g.base u from rfl, sent_publish,
    ite_eq_left lt]
  split
  · rw [List.getElem?_append_left len, found]
  · exact found

structure Keeps (x y : Option (Public.Group U P)) : Prop where
  positive : 0 ∉ visible x → 0 ∉ visible y
  stable : ∀ u c e, index x u c = some e → index y u c = some e

theorem Keeps.refl (s : Option (Public.Group U P)) : Keeps s s :=
  ⟨id, fun _ _ _ ↦ id⟩

theorem issue_keeps (g : Public.Group U P) (u : U) (m : Message U P) :
    Keeps (some g) (g.issue u m).state := by
  constructor
  · intro h
    change 0 ∉ insert g.rank g.seen
    exact fun mem ↦ (Finset.mem_insert.mp mem).elim
      (fun eq ↦ (Nat.succ_ne_zero _) eq.symm) h
  · intro x d i h
    exact stable (g := g) (u := x) (c := d) h u m

theorem deliver_keeps (g : Public.Group U P) (u : U) (c : Nat) (x : U) :
    Keeps (some g) (g.deliver u c x).state := by
  unfold Public.Group.deliver
  split
  · exact Keeps.refl _
  · split_ifs <;> exact ⟨id, fun _ _ _ ↦ id⟩

theorem process_keeps (I : Public.Inputs U P) (k : Nat) (s : Option (Public.Group U P))
    (r : Request U) : Keeps s (I.process k s r).state := by
  cases s with
  | none =>
    cases r with
    | create u others =>
      cases others
      · exact ⟨fun _ ↦ Finset.notMem_empty _, fun _ _ _ h ↦ by contradiction⟩
      · exact Keeps.refl _
    | _ => exact Keeps.refl _
  | some g =>
    cases r with
    | create u others => cases others <;> exact Keeps.refl _
    | add | remove | update =>
      rw [Public.Inputs.process]
      split
      · exact issue_keeps _ _ _
      · exact Keeps.refl _
    | deliver => exact deliver_keeps _ _ _ _
    | _ => exact Keeps.refl _

def Free (s : Public.State U P) (i : Nat) : Prop :=
  ∀ u c, index s.1 u c = some (i + 1) → (u, c) ∉ s.2

theorem plain_stable (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (r : Request U) :
    let next := (I.plain k s r).state
    Keeps s.1 next.1 ∧ s.2 ⊆ next.2 := by
  cases r with
  | challenge u c | reveal u c =>
    refine ⟨Keeps.refl _, ?_⟩
    change s.2 ⊆ (Public.fetch s u c).state.2
    simp only [Public.fetch]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  | _ => exact ⟨process_keeps I k s.1 _, Finset.Subset.refl _⟩

theorem earlier (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (r : Request U) : ∀ i, Free (I.plain k s r).state i → Free s i := by
  obtain ⟨keeps, sub⟩ := plain_stable I k s r
  exact fun _ fresh u c h used ↦ fresh u c (keeps.stable _ _ _ h) (sub used)

theorem spent {s : Public.State U P} {p : Public.Root U P}
    (pos : 0 ∉ visible s.1) (read : Public.read s u c = some p) :
    Free s (p.op - 1) ∧ ¬ Free (Public.fetch s u c).state (p.op - 1) := by
  obtain ⟨_, _, g, group, idx, mem, _⟩ := Public.address read
  have ne : p.op ≠ 0 := by
    intro h
    apply pos
    rw [group, ← h]
    exact mem
  have lookup : index s.1 u c = some (p.op - 1 + 1) := by
    rw [group, Nat.sub_add_cancel (by omega : 1 ≤ p.op)]
    exact idx
  constructor
  · intro v d alt
    rw [group] at lookup alt
    rw [unique (g := g) (u := v) (c := d) (v := u) (d := c) alt lookup]
    intro used
    simp [Public.read, used] at read
  · intro free
    apply free u c lookup
    simp [Public.fetch, read]

theorem plain_spent (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (r : Request U) (pos : 0 ∉ visible s.1) {p : Public.Root U P}
    (ok : (I.plain k s r).reply = .inr (some p)) :
    Free s (p.op - 1) ∧ ¬ Free (I.plain k s r).state (p.op - 1) := by
  cases r with
  | challenge u c | reveal u c => exact spent (u := u) (c := c) pos (Sum.inr.inj ok)
  | _ => contradiction

theorem script_once (I : Public.Inputs U P) (k : Nat) (s : Public.State U P)
    (j : Nat) (save : Transcript U → T) (a : Strategy U (Exposed.AnswerTo U P n))
    (out : Public.Root U P → Bits n) (pos : 0 ∉ visible s.1) :
    ((I.script k s j save a).fill out).Once (Free s) := by
  induction a generalizing s j save with
  | stop => trivial
  | ask r next ih =>
    let ans := I.plain k s r
    let go := fun y ↦ I.script k ans.state (j + r.cost) (fun tr ↦ save (tr.record r ans)) (next y)
    have tail (y) : ((go y).fill out).Once (Free ans.state) :=
      ih y _ _ _ ((plain_stable I k s r).1.positive pos)
    have prev := earlier I k s r
    rw [Public.Inputs.script]
    change ((Public.reading r j ans go).fill out).Once (Free s)
    rw [Public.reading]
    cases hit : ans.reply with
    | inl => exact (tail _).mono prev
    | inr a =>
      cases a with
      | none => exact (tail _).mono prev
      | some p =>
        obtain ⟨now, denied⟩ := plain_spent I k s r pos hit
        have rest (y) : ((go y).fill out).Once (fun i ↦ Free s i ∧ i ≠ p.op - 1) :=
          (tail y).mono fun i h ↦ ⟨prev i h, fun e ↦ denied (e ▸ h)⟩
        cases r <;> exact ⟨now, fun _ ↦ rest _⟩

theorem tree_once (I : Public.Inputs U P) (A : Game.Player U (Exposed.AnswerTo U P n))
    (k : Nat) (out : Public.Root U P → Bits n) :
    ((I.tree A k).fill out).Once (fun _ ↦ True) :=
  (script_once I k (none, ∅) 0 id _ out (Finset.notMem_empty _)).mono (fun _ _ ↦ trivial)

omit [DecidableEq U] in

theorem render_mask {q : Nat} (s : Render U P n q) (pad : Bits n) :
    Public.omitRoot s.index pad (s.output pad) = Public.omitRoot s.index pad
      (Public.offTarget s.index Exposed.zero s.other) := by
  funext p
  by_cases h : p.op - 1 = s.index <;>
    simp [Public.omitRoot, Render.output, Public.offTarget, h]

theorem resume_eq {q : Nat} (s : Render U P n q) (k : Nat)
    (A : Game.Player U (Exposed.AnswerTo U P n)) (pad : Bits n) :
    s.resume k A pad =
      if s.index < q then
        (((s.machine.tree A k).fill (Public.offTarget s.index Exposed.zero s.other)).continuation
          s.index (Selected.internal s.coins))
      else none := by
  rw [Render.resume, render_mask]
  split
  · rename_i lt
    rw [Public.Program.fill_mask, (tree_once _ _ _ _).mask_continuation]
    rw [ReadTree.continuation, ReadTree.continuation,
      ReadTree.probe_prefix _ (Selected.internal_prefix s.coins pad lt)]
  · rfl

theorem render_value {q : Nat} (s : Render U P n q) (k : Nat)
    (A : Game.Player U (Exposed.AnswerTo U P n)) (pad z : Bits n) :
    (Exposed.program s.machine A k s.index s.coins s.other z).value =
      match s.resume k A pad with
      | none => false
      | some next => verdict k (next z) := by
  rw [Bool.eq_iff_iff, Exposed.program_iff, resume_eq]
  by_cases lt : s.index < q
  · rw [ite_eq_left lt]
    cases ((s.machine.tree A k).fill (Public.offTarget s.index Exposed.zero s.other)).continuation
      s.index (Selected.internal s.coins) <;>
      simp [lt, Public.accept, verdict, check_iff, Game.Accept]
  · simp [lt]

end Proofs.BeeKEM.Security.Cost.Path.Scope
