module

public import Proofs.BeeKEM.Security.LivePublicProjection
public import Proofs.BeeKEM.Security.ReplayCoupling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat} {T : Type}

namespace Public

def respond (out : Root U P → Bits n) (a : Frame U P) :
    Answer (State U P) (Controller.Reply n (Reply U P)) :=
  ⟨a.state, a.reply.map id (Option.map out), a.op, a.seen, false⟩

theorem respond_record (out : Root U P → Bits n) (a : Frame U P) (r : Request U) :
    r.record (respond out a) = r.record a := by cases r <;> rfl

def Addressed (a : Frame U P) : Prop :=
  ∀ p, a.reply = .inr (some p) → p.op = a.op

variable [DecidableEq U]

theorem address {s : State U P} {u : U} {c : Nat} {p : Root U P}
    (h : read s u c = some p) :
    p.author = u ∧ p.op = (fetch s u c).op ∧
      ∃ g, s.1 = some g ∧ g.index u c = some p.op ∧ p.op ∈ g.seen ∧
        g.net.isUpdate p.op = true ∧ p.tree = g.net.materialize (g.net.dag.past p.op) := by
  unfold read at h
  split at h
  · contradiction
  cases hs : s.1 with
  | none => simp [hs] at h
  | some g =>
    simp only [hs, Option.bind_some, Group.root] at h
    cases idx : g.index u c with
    | none => simp [idx] at h
    | some i =>
      simp only [idx, Option.bind_some] at h
      split at h
      · rename_i valid
        obtain rfl := Option.some.inj h
        exact ⟨rfl, by simp [fetch, hs, idx], g, rfl, idx, valid.1, valid.2.2, rfl⟩
      · contradiction

theorem fetch_addressed (s : State U P) (u : U) (c : Nat) : Addressed (fetch s u c) :=
  fun _ h ↦ (address (s := s) (u := u) (c := c) (Sum.inr.inj h)).2.1

theorem Inputs.addressed (I : Inputs U P) (k : Nat) (s : State U P) (r : Request U) :
    Addressed (I.plain k s r) := by
  cases r with
  | challenge | reveal => exact fetch_addressed _ _ _
  | _ => intro p h; contradiction

end Public

variable [DecidableEq U]

def projectAnswer (a : Answer (Controller.State U (State U Ω P))
    (Controller.Reply n (Reply U P))) :
    Answer (Public.State U P) (Controller.Reply n (Reply U P)) :=
  ⟨project a.state, a.reply, a.op, a.seen, false⟩

theorem project_record (a : Answer (Controller.State U (State U Ω P))
    (Controller.Reply n (Reply U P))) (r : Request U) :
    r.record (projectAnswer a) = r.record a := by cases r <;> rfl

namespace Data

variable (D : Data U Ω P n) (s : Controller.State U (State U Ω P))

theorem fetch_project (src : D.Sourced s.1) (u : U) (c : Nat) :
    Public.respond (D.rootOutput s.1.seed) (Public.fetch (project s) u c) =
      projectAnswer (n := n) ⟨(D.controller.fetch s u c).state,
        .inr (D.controller.fetch s u c).reply, (D.controller.fetch s u c).op,
        (D.controller.fetch s u c).seen, false⟩ := by
  have got := D.read_project s src u c
  have used : (Public.read (project s) u c).isSome = (D.controller.read s u c).isSome := by
    rw [← got, Option.isSome_map]
  have idx : ((project s).1.bind fun g ↦ g.index u c) = D.controller.index s.1 u c := by
    rcases s with ⟨⟨_, _ | _⟩, _⟩ <;> rfl
  have seen : (project s).1.elim ∅ Public.Group.seen = (D.controller.sample s.1).seen := by
    rcases s with ⟨⟨_, _ | _⟩, _⟩ <;> rfl
  simp only [Public.respond, Public.fetch, Controller.fetch, Sum.map_inr, used, idx, seen, got]
  rfl

variable (k : Nat) (r : Request U)

theorem plain_project (src : D.Sourced s.1) :
    Public.respond (D.rootOutput s.1.seed)
        ((D.publicInputs s.1.seed).plain k (project s) r) =
      projectAnswer (D.controller.plain k s.1.seed s r) := by
  cases r with
  | challenge u c | reveal u c => exact D.fetch_project s src u c
  | _ =>
    let lift := fun a : Public.Change U P ↦
      Answer.mk (a.state, s.2) (Sum.inl (β := Option (Bits n)) a.reply) a.op a.seen false
    exact congrArg lift (D.process_project s.1 src k _).symm

theorem plain_progress :
    D.Progress s.1 (D.controller.plain k s.1.seed s r).state.1 := by
  cases r with
  | challenge | reveal => exact Progress.refl _ _
  | compromise u => exact (D.transition k s.1 (.compromise u)).progress
  | _ => exact (D.transition k s.1 _).progress

theorem plain_state (src : D.Sourced s.1) :
    ((D.publicInputs s.1.seed).plain k (project s) r).state =
      project (D.controller.plain k s.1.seed s r).state :=
  congrArg Answer.state (D.plain_project s k r src)

theorem plain_record (src : D.Sourced s.1) :
    r.record ((D.publicInputs s.1.seed).plain k (project s) r) =
      r.record (D.controller.plain k s.1.seed s r) := by
  rw [← Public.respond_record (D.rootOutput s.1.seed), D.plain_project s k r src, project_record]

theorem root_hit (src : D.Sourced s.1) {u : U} {c : Nat} {z : Bits n}
    (got : D.controller.read s u c = some z) :
    let w := D.sample s.1
    ∃ p, Public.read (project s) u c = some p ∧ p.author = u ∧
      p.op = (D.controller.fetch s u c).op ∧ p.op ∈ w.seen ∧
      p.tree = w.net.materialize (w.net.dag.past p.op) ∧ D.rootOutput s.1.seed p = z := by
  obtain ⟨_, i, τ, idx, hi, up, rfl⟩ := Controller.read_iff.mp got
  obtain ⟨p, pr, out⟩ := Option.map_eq_some_iff.mp ((D.read_project s src u c).trans got)
  obtain ⟨owner, _, g, hg, addr, _, _, tree⟩ := Public.address pr
  have idx' : ((project s).1.bind fun b ↦ b.index u c) = D.controller.index s.1 u c := by
    rcases s with ⟨⟨_, _ | _⟩, _⟩ <;> rfl
  rw [hg, Option.bind_some, addr, idx] at idx'
  have hit := Option.some.inj idx'
  refine ⟨p, pr, owner, by simp [Controller.fetch, hit, idx], hit.symm ▸ hi, ?_, out⟩
  rcases s with ⟨⟨_, _ | _⟩, _⟩
  · contradiction
  · obtain rfl := Option.some.inj hg
    exact tree

end Data
end Proofs.BeeKEM.Security.Live
