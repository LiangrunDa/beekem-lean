module

public import Proofs.BeeKEM.Security.Publication

@[expose] public section

namespace Proofs.BeeKEM.Security.SessionExample

open IdealSecret SingleChallenge

def bits (p : Fin 4) (i : Fin 2) : Bool := p.val.testBit i.val

abbrev suite : Suite where
  PK := Fin 4
  SK := Bits 2
  DK := Bool × Bool
  CT := (Bool × Bool) → Option (Bits 2)
  Coins := Unit
  eqPK := inferInstance
  share p s := (bits p 0 && s 0, bits p 1 && s 1)
  enc k m _ := fun d ↦ if d = k then some m else none
  dec k c := c k

def keys : Keys suite where
  sk := bits
  symmetry a b := congrArg₂ Prod.mk (Bool.and_comm (bits b 0) (bits a 0))
    (Bool.and_comm (bits b 1) (bits a 1))

theorem roundtrip (e : Trial suite) : e.ok := by simp [Trial.ok, suite]

def tape : Tape suite where
  key j := if j = 0 then 1 else 2
  dummy _ := 3
  coins _ _ := ()

def graph : DAG where
  past _ := ∅
  ranked := by simp
  trans := by simp

def initial : Tree Unit suite := .createGroup () 0

def ops (_ : Nat) : Action Unit suite := .update () tape

def net : Network Unit suite where
  dag := graph
  creator := ()
  initial := 0
  msg i := (ops i).send keys initial

def patch : Patch suite := (initial.plan keys () tape).path

inductive Phase
  | ready | created | updated

def seen : Phase → View
  | .updated => {1}
  | _ => ∅

def sample (s : Phase) : Sample Unit suite where
  net := net
  keys := keys
  ops := ops
  seen := seen s
  closed := fun _ _ ↦ Finset.empty_subset _
  honest := by
    intro i _
    rw [show net.dag.past i = ∅ from rfl, net.start]
    exact ⟨⟨0, rfl⟩, rfl⟩

theorem correct (s : Phase) : (sample s).Correct :=
  Network.correctness (sample s).closed (sample s).honest (fun _ _ e _ ↦ roundtrip e)

def step : Phase → Request Unit → Answer Phase Bool
  | .ready, .create _ [] => ⟨.created, true, 0, ∅, false⟩
  | .created, .update _ => ⟨.updated, true, 1, {1}, false⟩
  | s, _ => ⟨s, false, 0, seen s, false⟩

def controller : Controller Unit Unit Phase Bool suite 2 where
  init _ _ := (.ready, true)
  step _ _ := step
  sample := sample
  index s _ ctr := match s, ctr with
    | .updated, 2 => some 1
    | _, _ => none
  encode := ⟨id, Function.injective_id⟩

theorem publishes : controller.Publishes where
  empty _ _ := rfl
  new := by
    intro _ _ s r nc nr
    clear nc nr
    cases s <;> cases r <;> try exact Keeps.refl _ _
    case ready.create _ xs => cases xs <;> exact Keeps.refl _ _
    case created.update =>
      intro a i hi
      have eq := Finset.mem_singleton.mp (show i ∈ ({1} : View) from hi)
      subst i
      exact .inr rfl

abbrev Draw := Coins Unit (Bits 2)
abbrev State := Controller.State Unit Phase × Nat

def before (k : Nat) (ω : Draw) : State :=
  let G := controller.source.game
  let start := G.init k ω
  let first := G.call k ω start.1 (.create () []) none
  (G.call k ω first.state (.update ()) none).state

theorem before_eq (k : Nat) (ω : Draw) : before k ω = ((.updated, ∅), 0) := rfl

theorem read_root (k : Nat) (ω : Draw) :
    controller.read (before k ω).1 () 2 = some (bits 2) := by
  have got := Controller.update_read (D := controller) (s := (before k ω).1)
    (u := ()) (ctr := 2) (i := 1) (τ := tape) (by simp [before_eq]) rfl
    (Finset.mem_singleton_self 1) rfl
  change controller.read _ _ _ = some (bits (tape.key (net.materialize ∅).depth)) at got
  rw [net.start] at got
  exact got

theorem historical_root :
    ((net.historical {1} 1).secret keys).map controller.encode = some (bits 2) := by
  have hist := Network.historical_next (sample .updated).closed (sample .updated).honest
    (i := 1) (Finset.mem_singleton_self 1)
  change net.historical {1} 1 = (ops 1).next keys (net.materialize ∅) at hist
  rw [hist, net.start]
  rfl

def call (k : Nat) (ω : Draw) (s : State) (r : Request Unit) (b : Bool) :=
  controller.transition k ω s.1 s.2 r b

theorem real_reply (k : Nat) (ω : Draw) :
    (call k ω (before k ω) (.challenge () 2) true).reply =
      .inr (((net.historical {1} 1).secret keys).map controller.encode) := by
  rw [historical_root, call, (controller.challenge _ _ _ _ _ _ _).2, read_root]
  rfl

theorem ideal_reply (k : Nat) (ω : Draw) :
    (call k ω (before k ω) (.challenge () 2) false).reply = .inr (some (ω.2 0)) := by
  rw [call, (controller.challenge _ _ _ _ _ _ _).2, read_root]
  rfl

def Denied (k : Nat) (ω : Draw) (s : State) : Prop :=
  ∀ b, (call k ω s (.reveal () 2) b).reply = .inr none ∧
    (call k ω s (.challenge () 2) b).reply = .inr none ∧
    (call k ω s (.challenge () 2) b).state.2 = s.2 + 1

theorem denied (k : Nat) (ω : Draw) (s : State) (used : ((), 2) ∈ s.1.2) :
    Denied k ω s := by
  intro b
  have hz := controller.read_spent used
  have hc := controller.challenge k ω s.1 s.2 () 2 b
  have hr := controller.reveal k ω s.1 s.2 () 2 b
  simp only [call, hc.1, hc.2, hr.2, hz, Option.map_none, and_self]

theorem after_reveal (k : Nat) (ω : Draw) :
    let a := call k ω (before k ω) (.reveal () 2) true
    a.reply = .inr (some (bits 2)) ∧ Denied k ω a.state := by
  refine ⟨?_, denied _ _ _ ?_⟩
  · rw [call, (controller.reveal _ _ _ _ _ _ _).2, read_root]
  · rw [call, (controller.reveal _ _ _ _ _ _ _).1]
    exact Controller.fetch_used (read_root k ω)

theorem after_challenge (k : Nat) (ω : Draw) (b : Bool) :
    Denied k ω (call k ω (before k ω) (.challenge () 2) b).state := by
  apply denied
  rw [call, (controller.challenge _ _ _ _ _ _ _).1]
  exact Controller.fetch_used (read_root k ω)

def received : Controller.Reply 2 Bool → Bool
  | .inr (some _) => true
  | _ => false

def player : Game.Player Unit (Controller.Reply 2 Bool) := fun _ ↦
  .ask (.create () []) fun _ ↦ .ask (.update ()) fun _ ↦
    .ask (.challenge () 2) fun answer ↦ .stop (received answer)

theorem log_eq (k : Nat) (ω : Draw) (w : Nat → Bool) :
    (controller.source.game.run player k w ω).log =
      [.create () 0, .update () 1, .challenge () 2 1] := by
  cases hw : w 0 <;> simp only [Game.run, player, Game.execute, Transcript.record,
    Request.record, Request.cost, Nat.zero_add, hw] <;> rfl

theorem final_eq (k : Nat) (ω : Draw) (w : Nat → Bool) :
    controller.final player k w ω = sample .updated := by
  cases hw : w 0 <;> simp only [Controller.final, Game.finalState, player, Game.finish,
    Request.cost, Nat.zero_add, hw] <;> rfl

theorem resolved (k : Nat) (ω : Draw) :
    controller.index .created () 2 = none ∧ controller.index (before k ω).1.1 () 2 = some 1 ∧
    1 ∈ (controller.sample (before k ω).1.1).seen ∧ ops 1 = .update () tape :=
  ⟨rfl, rfl, Finset.mem_singleton_self 1, rfl⟩

theorem graph_eq (k : Nat) (ω : Draw) (w : Nat → Bool) :
    (controller.source.game.run player k w ω).dag = graph := by
  rw [← controller.final_graph, final_eq]
  rfl

theorem got_reply (k : Nat) (ω : Draw) (w : Nat → Bool) :
    (controller.source.game.run player k w ω).guess = true := by
  change received (call k ω (before k ω) (.challenge () 2) (w 0)).reply = true
  cases w 0
  · rw [ideal_reply]; rfl
  · rw [real_reply, historical_root]; rfl

theorem one_call : (sample .updated).calls.length = 1 := by
  change (net.trials keys ops {1}).length = 1
  rw [Network.trials, Finset.sort_singleton, List.flatMap_cons,
    show net.dag.past 1 = ∅ from rfl, net.start]
  rfl

theorem recover :
    net.recover {1} 1 () (net.wallet keys {1} () .all) = some (bits 2) := by
  have member : (net.materialize (net.dag.past 1)).Member () := by
    rw [show net.dag.past 1 = ∅ from rfl, net.start]
    exact ⟨0, rfl⟩
  have delivery := (correct .updated).updates 1 (Finset.mem_singleton_self 1) () tape rfl () member
  change net.Delivery keys {1} 1 () (tape.key (net.materialize ∅).depth) at delivery
  rw [net.start] at delivery
  exact delivery.2.1

theorem challenged (k : Nat) (ω : Draw) (w : Nat → Bool) :
    Challenged (controller.source.game.run player k w ω) 0 net keys ops {1} 1 patch := by
  have logged := (publishes.recorded player k w ω).1
  rw [final_eq] at logged
  refine ⟨(graph_eq k ω w).symm, (sample .updated).closed, (sample .updated).honest, logged,
    Finset.mem_singleton_self 1, ⟨(), 2, ?_⟩, ⟨(), initial.direct (), rfl⟩⟩
  rw [log_eq]
  rfl

theorem regression (k : Nat) (ω : Draw) (w : Nat → Bool) :
    let t := controller.source.game.run player k w ω
    let y := controller.final player k w ω
    y.net.dag = t.dag ∧ t.dag = graph ∧ y.seen = {1} ∧
      challengeCount t.log = 1 ∧ addCount t.log = 0 ∧ Game.updateIds t.log = [1] ∧
      BeePred t.dag k t.log ∧ t.guess = true ∧ y.calls.length = 1 ∧ y.Correct := by
  refine ⟨controller.final_graph player k w ω, graph_eq k ω w, ?_, ?_, ?_, ?_, ?_,
    got_reply k ω w, ?_, ?_⟩
  · rw [final_eq]; rfl
  · rw [log_eq]; rfl
  · rw [log_eq]; rfl
  · rw [log_eq]; rfl
  · rw [log_eq]; simp [BeePred]
  · rw [final_eq]; exact one_call
  · rw [final_eq]; exact correct .updated

end Proofs.BeeKEM.Security.SessionExample
