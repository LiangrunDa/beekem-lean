module

public import Proofs.BeeKEM.Security.LiveState

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Data

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat}
variable (D : Data U Ω P n) (s : State U Ω P) (r : Request U)

structure Outcome where
  answer : Answer (State U Ω P) (Reply U P)
  progress : D.Progress s answer.state
  growth : answer.state.rank ≤ s.rank + 1
  keeps : Keeps (D.sample s) (D.sample answer.state) (r.record answer)
  check : Checks (D.sample answer.state) → answer.autoWin = false

def stay (response : Reply U P) (seen : View := ∅) : D.Outcome s r where
  answer := ⟨s, response, 0, seen, false⟩
  progress := Progress.refl D s
  growth := Nat.le_succ _
  keeps := Keeps.refl _ _
  check _ := rfl

variable (ω : Ω)

def openGroup (u : U) : D.Outcome ⟨ω, none⟩ (.create u []) where
  answer := ⟨⟨ω, some (D.create ω u)⟩, .created u (D.initial ω u), 0, ∅, false⟩
  progress := D.create_progress ω u
  growth := Nat.le_succ 1
  keeps _ h := False.elim (Finset.notMem_empty _ h)
  check _ := rfl

variable (g : Group U P)

def issue (a : Action U P) (src : D.supplied ω g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank (r.record b) (a.send g.whole.keys (g.tree a.author))) :
    D.Outcome ⟨ω, some g⟩ r :=
  if ok : g.permitted a = true then
    let legal := ((g.permitted_iff a).mp ok).1
    let next := g.publish a legal
    let ans : Answer (State U Ω P) (Reply U P) :=
      ⟨⟨ω, some next⟩, .published (g.count a.author + 1) (next.entry g.rank), g.rank,
        next.whole.seen, false⟩
    { answer := ans
      progress := D.publish_progress ω g a legal src
      growth := (g.publish_rank a legal).le
      keeps := by
        intro i hi
        change (i ∈ g.whole.seen ∧ g.whole.net.msg i = (g.network a).msg i) ∨
          Published i (r.record ans) ((g.network a).msg i)
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [g.msg_new]
          exact .inr (made ans rfl)
        · exact .inl ⟨hi, ((g.unchanged a).msg i hi).symm⟩
      check _ := rfl }
  else D.stay ⟨ω, some g⟩ r .denied

def deliver (k : Nat) (u : U) (c : Nat) (x : U) :
    D.Outcome ⟨ω, some g⟩ (.deliver u c x) :=
  match idx : g.index u c with
  | none => D.stay ⟨ω, some g⟩ _ .denied
  | some i =>
    if g.ready x i then
      let hi := (Group.index_sound idx).1
      let next := g.receive x i hi
      { answer := ⟨⟨ω, some next⟩, .delivered i, i, next.inbox x,
          next.mismatch x i k D.encode⟩
        progress := D.receive_progress ω g x i hi
        growth := Nat.le_succ g.rank
        keeps := Keeps.refl _ _
        check := fun ok ↦ next.mismatch_false x i k D.encode (g.received_mem x i hi) ok }
    else D.stay ⟨ω, some g⟩ _ .denied

def transition (k : Nat) :
    (q : State U Ω P) → (req : Request U) → D.Outcome q req
  | q, .compromise u => D.stay q _ (.snapshot (D.snapshot q k u)) (q.inbox u)
  | ⟨ω, none⟩, .create u [] => D.openGroup ω u
  | ⟨ω, some g⟩, .add u x =>
    D.issue (.add u x) ω g (.add u x (D.initial ω x)) rfl
      (fun _ h ↦ ⟨u, by simp [Request.record, h]⟩)
  | ⟨ω, some g⟩, .remove u x =>
    D.issue (.remove u x) ω g (.remove u x) trivial
      (fun _ h ↦ ⟨u, by simp [Request.record, h]⟩)
  | ⟨ω, some g⟩, .update u =>
    D.issue (.update u) ω g (.update u (D.tape ω u g.rank)) rfl
      (fun _ h ↦ by simp [Published, Request.record, Action.send, h])
  | ⟨ω, some g⟩, .deliver u c x => D.deliver ω g k u c x
  | q, req => D.stay q req .denied

def controller : Controller U Ω (State U Ω P) (Reply U P) P n where
  init _ seed := (⟨seed, none⟩, .ready (D.initial seed))
  step k _ q req := (D.transition k q req).answer
  sample := D.sample
  index := State.index
  encode := D.encode

theorem publishes : D.controller.Publishes :=
  ⟨fun _ _ ↦ rfl, fun k _ q req _ _ ↦ (D.transition k q req).keeps⟩

theorem appendOnly : D.controller.AppendOnly :=
  fun k _ q req _ _ ↦ (D.transition k q req).progress.extendsSample.retained

theorem closed (k : Nat) :
    let w := D.controller.sample (D.controller.step k ω s r).state
    w.net.dag.Closed w.seen ∧ w.net.Honest w.keys w.ops w.seen :=
  ⟨Sample.closed _, Sample.honest _⟩

theorem sourced (k : Nat) (h : D.Sourced s) :
    D.Sourced (D.controller.step k ω s r).state :=
  (D.transition k s r).progress.sourced h

theorem local_views (k : Nat) (u : U) :
    let q := (D.controller.step k ω s r).state
    let w := D.controller.sample q
    s.inbox u ⊆ q.inbox u ∧ q.inbox u ⊆ w.seen ∧ w.net.dag.Closed (q.inbox u) ∧
      w.net.Honest w.keys w.ops (q.inbox u) := by
  refine ⟨(D.transition k s r).progress.inbox u, ?_⟩
  cases (D.controller.step k ω s r).state with
  | mk _ group =>
    cases group with
    | none =>
      exact ⟨Finset.empty_subset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | some b => exact ⟨b.sub u, b.closed u, (b.localSample u).honest⟩

theorem compromise (k : Nat) (u : U) :
    D.controller.step k ω s (.compromise u) =
      ⟨s, .snapshot (D.snapshot s k u), 0, s.inbox u, false⟩ := by
  cases s
  rfl

theorem delivery (k : Nat) (u x : U) (c i : Nat) (idx : g.index u c = some i)
    (ready : g.ready x i = true) :
    let t := g.receive x i (Group.index_sound idx).1
    D.controller.step k ω ⟨ω, some g⟩ (.deliver u c x) =
      ⟨⟨ω, some t⟩, .delivered i, i, t.inbox x, t.mismatch x i k D.encode⟩ := by
  change (D.deliver ω g k u c x).answer = _
  unfold deliver
  split
  · grind
  · rename_i j hj
    obtain rfl : j = i := Option.some.inj (hj.symm.trans idx)
    rw [ite_eq_left ready]

end Proofs.BeeKEM.Security.Live.Data
