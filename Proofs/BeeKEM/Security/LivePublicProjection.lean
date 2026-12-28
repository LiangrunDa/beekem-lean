module

public import Proofs.BeeKEM.Security.LivePublicMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}

namespace Group

variable (g : Group U P)

def project : Public.Group U P where
  net := g.whole.net
  seen := g.whole.seen
  author i := (g.whole.ops i).author
  inbox := g.inbox
  closed := g.whole.closed
  sub := g.sub
  localClosed := g.closed

theorem project_publish (a : Action U P) (legal : a.Enabled (g.tree a.author)) :
    (g.publish a legal).project =
      g.project.publish a.author (a.send g.whole.keys (g.tree a.author)) := by
  have he : (fun i ↦ (g.actions a i).author) =
      (fun i ↦ if i = g.rank then a.author else (g.whole.ops i).author) := by
    funext i
    unfold actions
    split <;> rfl
  unfold project
  dsimp only [publish, published, Public.Group.publish]
  rw [he]
  rfl

theorem project_receive (x : U) (i : Nat) (hi : i ∈ g.whole.seen) :
    (g.receive x i hi).project = g.project.receive x i hi := rfl

@[simp] theorem project_index (u : U) (c : Nat) : g.project.index u c = g.index u c := rfl

@[simp] theorem project_ready (x : U) (i : Nat) :
    g.project.ready x i = g.ready x i := rfl

end Group

def State.project (q : State U Ω P) : Option (Public.Group U P) := q.group.map Group.project

def project (s : Controller.State U (State U Ω P)) : Public.State U P := (s.1.project, s.2)

def projectChange (a : Answer (State U Ω P) (Reply U P)) : Public.Change U P :=
  ⟨a.state.project, a.reply, a.op, a.seen, false⟩

namespace Data

variable (D : Data U Ω P n) (ω : Ω)

def publicInputs : Public.Inputs U P where
  initial := D.initial ω
  patch u i t := (t.plan (D.keys ω) u (D.tape ω u i)).path
  compromise _ ps := ps.map fun p ↦ (p, (D.keys ω).sk p)

def rootOutput (p : Public.Root U P) : Bits n :=
  D.encode ((D.keys ω).sk ((D.tape ω p.author p.op).key p.tree.depth))

theorem project_graph (s : Controller.State U (State U Ω P)) :
    Public.graph (project s) = D.controller.source.graph s := by
  rcases s with ⟨⟨_, _ | _⟩, _⟩ <;> rfl

theorem snapshot_project (q : State U Ω P) (src : D.Sourced q) (k : Nat) (u : U) :
    (D.publicInputs q.seed).snapshot q.project k u = D.snapshot q k u := by
  rcases q with ⟨seed, _ | g⟩
  · simp [State.project, snapshot, State.inbox, State.count, Public.Inputs.snapshot, publicInputs,
      personalKeys, Public.Inputs.retained, pending, List.map_take]
  · have keys : g.whole.keys = D.keys seed := src.keys
    change Snapshot.mk (g.inbox u) (g.count u)
        (if g.whole.net.issued (g.inbox u) u = ∅ then none else some (g.tree u)) (g.history u)
        _ = Snapshot.mk (g.inbox u) (g.count u)
        (if g.whole.net.issued (g.inbox u) u = ∅ then none else some (g.tree u)) (g.history u) _
    congr 1
    change (if g.whole.net.issued (g.inbox u) u = ∅ then [D.initial seed u].take k
            else g.whole.net.archive (g.inbox u) u (.last k)).map
          (fun p ↦ (p, (D.keys seed).sk p)) =
        if g.whole.net.issued (g.inbox u) u = ∅ then D.pending seed k u
        else g.whole.net.wallet g.whole.keys (g.inbox u) u (.last k)
    split
    · simp [pending, List.map_take]
    · rw [keys]
      rfl

variable (g : Group U P)

theorem issue_project (r : Request U) (a : Action U P) (src : D.supplied ω g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    projectChange (D.issue r ω g a src made).answer =
      if g.permitted a then g.project.issue a.author (a.send g.whole.keys (g.tree a.author))
      else Public.denied (some g.project) := by
  unfold issue
  split
  · rename_i ok
    let legal := ((g.permitted_iff a).mp ok).1
    let h := g.publish a legal
    change Answer.mk (some h.project)
      (Reply.published (g.count a.author + 1) (h.project.entry g.rank)) g.rank h.project.seen false = _
    dsimp only [h]
    rw [g.project_publish]
    rfl
  · rfl

theorem deliver_project (k : Nat) (u : U) (c : Nat) (x : U) :
    projectChange (D.deliver ω g k u c x).answer = g.project.deliver u c x := by
  unfold deliver Public.Group.deliver
  rw [g.project_index]
  split
  · rename_i idx
    rw [idx]
    rfl
  · rename_i i idx
    conv_rhs => rw [idx]
    dsimp only
    have hi : i ∈ g.project.seen := (Group.index_sound idx).1
    rw [dite_eq_left hi, g.project_ready]
    split <;> rfl

theorem process_project (q : State U Ω P) (src : D.Sourced q) (k : Nat) (r : Request U) :
    projectChange (D.transition k q r).answer =
      (D.publicInputs q.seed).process k q.project r := by
  rcases q with ⟨seed, group⟩
  cases r with
  | compromise u =>
    rw [Public.Inputs.process, D.snapshot_project _ src]
    cases group <;> rfl
  | create _ list => cases group <;> cases list <;> rfl
  | challenge | reveal => cases group <;> rfl
  | add | remove =>
    cases group with
    | none => rfl
    | some b =>
      erw [transition, D.issue_project]
      rfl
  | update =>
    cases group with
    | none => rfl
    | some b =>
      have keys : b.whole.keys = D.keys seed := src.keys
      erw [transition, D.issue_project, keys]
      rfl
  | deliver =>
    cases group with
    | none => rfl
    | some b => exact D.deliver_project _ _ _ _ _ _

theorem root_project (src : D.Sourced ⟨ω, some g⟩) (u : U) (c : Nat) :
    (g.project.root u c).map (D.rootOutput ω) =
      D.controller.lookup ⟨ω, some g⟩ u c := by
  let w := g.whole
  change ((g.index u c).bind fun i ↦
      if i ∈ w.seen ∧ (w.ops i).author = u ∧ w.net.isUpdate i = true then
        some (Public.Root.mk u i (w.net.materialize (w.net.dag.past i)))
      else none).map (D.rootOutput ω) =
    (g.index u c).bind fun i ↦
      if i ∈ w.seen ∧ (w.ops i).author = u then
        ((w.ops i).output w.keys (w.net.materialize (w.net.dag.past i))).map D.encode
      else none
  cases idx : g.index u c with
  | none => rfl
  | some i =>
    have valid : i ∈ w.seen ∧ (w.ops i).author = u := Group.index_sound idx
    have supplied : D.supplied ω i (w.ops i) := src.action i valid.1
    have keys : w.keys = D.keys ω := src.keys
    have owner := valid.2
    dsimp only [Option.bind_some]
    rw [ite_eq_left valid]
    simp only [valid.1, valid.2, true_and, Network.isUpdate, (w.honest i valid.1).2]
    cases eq : w.ops i with
    | add | remove => rfl
    | update y τ =>
      rw [eq, Action.author] at owner
      rw [eq] at supplied
      change τ = D.tape ω y i at supplied
      subst u
      rw [supplied, keys]
      rfl

theorem read_project (s : Controller.State U (State U Ω P)) (src : D.Sourced s.1)
    (u : U) (c : Nat) :
    (Public.read (project s) u c).map (D.rootOutput s.1.seed) = D.controller.read s u c := by
  by_cases spent : (u, c) ∈ s.2
  · simp [Public.read, Controller.read, project, spent]
  · simp only [Public.read, Controller.read, project, spent, ↓reduceIte]
    rcases s with ⟨⟨seed, _ | b⟩, _⟩
    · rfl
    · exact D.root_project seed b src u c

end Data
end Proofs.BeeKEM.Security.Live
