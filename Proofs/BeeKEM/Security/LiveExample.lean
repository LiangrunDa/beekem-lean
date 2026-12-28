module

public import Proofs.BeeKEM.Security.LiveSuccess

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Example

open IdealSecret

abbrev Word := Bits 6

def bits (p : Fin 64) (j : Fin 6) : Bool := p.val.testBit j.val

abbrev suite : Suite where
  PK := Fin 64
  SK := Word
  DK := Word
  CT := Word → Option Word
  Coins := Unit
  eqPK := inferInstance
  share p s := fun j ↦ bits p j && s j
  enc k m _ := fun d ↦ if d = k then some m else none
  dec k c := c k

def keys : Keys suite where
  sk := bits
  symmetry _ _ := funext fun _ ↦ Bool.and_comm _ _

theorem good (w : Sample Bool suite) : Checks w :=
  Checks.of_calls fun _ _ ↦ by simp [Trial.ok, suite]

def tape (i : Nat) : Tape suite where
  key j := ⟨(8 * i + j) % 64, Nat.mod_lt _ (by decide)⟩
  dummy j := ⟨(8 * i + j + 4) % 64, Nat.mod_lt _ (by decide)⟩
  coins _ _ := ()

def data : Data Bool Unit suite 6 where
  anchor := false
  keys _ := keys
  initial _ u := if u then 1 else 0
  tape _ _ := tape
  encode := ⟨id, Function.injective_id⟩

abbrev G := Group Bool suite

def start : G := data.create () false

def add : Action Bool suite := .add false true 1

theorem start_tree : start.tree false = .createGroup false 0 := by
  change start.whole.net.materialize ∅ = _
  rw [Network.start]
  rfl

theorem can_add : add.Enabled (start.tree add.author) := by
  change (start.tree false).Member false ∧ (start.tree false).key true = none
  rw [start_tree]
  exact ⟨⟨0, rfl⟩, rfl⟩

def invited : G := start.publish add can_add

theorem invited_member (x : Bool) : (invited.tree false).Member x := by
  change ((start.publish add can_add).tree add.author).Member x
  rw [start.publish_tree, Action.membership can_add]
  cases x
  · exact ⟨.inl can_add.1, by simp [add, Action.Removes]⟩
  · exact ⟨.inr rfl, by simp [add, Action.Removes]⟩

theorem invitation_ready : invited.ready true 1 = true := by
  apply (invited.ready_iff true 1).mpr
  refine ⟨by decide, ?_, .inl (by decide)⟩
  rw [show invited.inbox true ∪ invited.whole.net.dag.atEvent 1 = invited.inbox false by decide]
  exact invited_member true

theorem invitation_present : 1 ∈ invited.whole.seen := by decide

def joined : G := invited.receive true 1 invitation_present

theorem joined_member (x y : Bool) : (joined.tree x).Member y := by
  have eq : joined.inbox x = invited.inbox false := by cases x <;> decide
  rw [Group.tree, eq]
  exact invited_member y

def updateA : Action Bool suite := .update false (tape 2)
def updateB : Action Bool suite := .update true (tape 3)

theorem readyA : updateA.Enabled (joined.tree updateA.author) := joined_member false false

def first : G := joined.publish updateA readyA

theorem readyB : updateB.Enabled (first.tree updateB.author) := by
  change (first.tree true).Member true
  rw [first, joined.publish_other updateA readyA (by decide : true ≠ updateA.author)]
  exact joined_member true true

def splitGroup : G := first.publish updateB readyB

def seen : View := {1, 2, 3}

theorem ids : splitGroup.whole.seen = seen := by decide

theorem concurrent : Concurrent splitGroup.whole.net.dag 2 3 := by
  exact ⟨by decide, by decide, by decide⟩

theorem fork : splitGroup.whole.net.dag.Fork seen := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  intro i hi
  simp [seen] at hi
  rcases hi with rfl | rfl | rfl <;> decide

theorem invitation_tree :
    splitGroup.whole.net.materialize {1} = invited.tree false := by
  have firstSub : ({1} : View) ⊆ first.whole.seen := by decide
  have joinSub : ({1} : View) ⊆ joined.whole.seen := by decide
  change (first.network updateB).materialize {1} = _
  rw [((first.unchanged updateB).restrict firstSub).materialize]
  change (joined.network updateA).materialize {1} = _
  rw [((joined.unchanged updateA).restrict joinSub).materialize]
  rfl

theorem merged_member (x : Bool) : (splitGroup.whole.net.materialize seen).Member x := by
  apply (Network.fork_membership fork x).mpr
  constructor
  · left
    rw [show splitGroup.whole.net.dag.prior seen = {1} by decide, invitation_tree]
    exact invited_member x
  · rintro ⟨i, hi, remove⟩
    rw [show splitGroup.whole.net.dag.batch seen = {2, 3} by decide] at hi
    simp at hi
    rcases hi with rfl | rfl <;> contradiction

theorem toB : splitGroup.ready true 2 = true := by
  apply (splitGroup.ready_iff true 2).mpr
  refine ⟨by decide, ?_, .inl (by decide)⟩
  rw [show splitGroup.inbox true ∪ splitGroup.whole.net.dag.atEvent 2 = seen by decide]
  exact merged_member true

def deliveredA : G := splitGroup.receive true 2 (by decide)

theorem toA : deliveredA.ready false 3 = true := by
  apply (deliveredA.ready_iff false 3).mpr
  refine ⟨by decide, ?_, .inl (by decide)⟩
  rw [show deliveredA.inbox false ∪ deliveredA.whole.net.dag.atEvent 3 = seen by decide]
  exact merged_member false

def merged : G := deliveredA.receive false 3 (by decide)

theorem converge (x : Bool) :
    merged.inbox x = seen ∧ merged.tree x = splitGroup.whole.net.materialize seen := by
  have eq : merged.inbox x = seen := by cases x <;> decide
  exact ⟨eq, by rw [Group.tree, eq]; rfl⟩

theorem blank_root (x : Bool) : (merged.tree x).secret keys = none := by
  rw [(converge x).2]
  exact Network.no_secret keys fork

theorem before (i : Nat) (h : i = 2 ∨ i = 3) :
    merged.whole.net.materialize (merged.whole.net.dag.past i) = invited.tree false := by
  have pred : merged.whole.net.dag.past i = {1} := by rcases h with rfl | rfl <;> decide
  rw [pred]
  exact invitation_tree

theorem depth : (invited.tree false).depth = 2 := by
  change ((start.publish add can_add).tree add.author).depth = _
  rw [start.publish_tree]
  change ((start.tree false).addMember true 1).depth = _
  rw [start_tree]
  rfl

theorem recoverA : merged.decrypt true 2 2 = some (bits 18) := by
  have mem : (merged.whole.net.materialize (merged.whole.net.dag.past 2)).Member true := by
    rw [before _ (.inl rfl)]
    exact invited_member true
  have result := Network.full_window_cuc (merged.closed true) (merged.localSample true).honest
    (good (merged.localSample true)) (i := 2) (k := 2) (u := false) (τ := tape 2)
    (by decide) rfl mem (by decide)
  rw [before _ (.inl rfl), depth] at result
  exact result

theorem recoverB : merged.decrypt false 3 2 = some (bits 26) := by
  have mem : (merged.whole.net.materialize (merged.whole.net.dag.past 3)).Member false := by
    rw [before _ (.inr rfl)]
    exact invited_member false
  have result := Network.full_window_cuc (merged.closed false) (merged.localSample false).honest
    (good (merged.localSample false)) (i := 3) (k := 2) (u := true) (τ := tape 3)
    (by decide) rfl mem (by decide)
  rw [before _ (.inr rfl), depth] at result
  exact result

abbrev Q := State Bool Unit suite
abbrev R := Controller.Reply 6 (Reply Bool suite)
abbrev Draw := SingleChallenge.Coins Unit Word

def rounds : List (Request Bool) :=
  [.create false [], .add false true, .deliver false 2 true,
   .update false, .update true, .deliver false 3 true, .deliver true 1 false]

def execute (k : Nat) (s : Q) : List (Request Bool) → Q
  | [] => s
  | r :: rs => execute k (data.controller.step k () s r).state rs

theorem count_eq (g : G) (u : Bool) : g.count u = g.base u + (g.authored u).card := by
  simp [Group.count, Group.sent]

theorem add_index : invited.index false 2 = some 1 := by
  have got := start.index_publish_new add can_add
  rw [show start.count add.author = 1 by rw [count_eq]; decide] at got
  exact got

theorem indexA : splitGroup.index false 3 = some 2 := by
  have got := joined.index_publish_new updateA readyA
  rw [show joined.count updateA.author = 2 by rw [count_eq]; decide] at got
  exact first.index_publish_stable false updateB readyB got

theorem indexB : deliveredA.index true 1 = some 3 := by
  have got := first.index_publish_new updateB readyB
  rw [show first.count updateB.author = 0 by rw [count_eq]; decide] at got
  exact got

theorem concurrent_execution (k : Nat) :
    execute k (data.controller.init k ()).1 rounds = ⟨(), some merged⟩ := by
  change execute k ⟨(), none⟩ rounds = _
  rw [rounds, execute, data.created]
  change execute k ⟨(), some start⟩ _ = _
  rw [execute, data.add_state () k start false true can_add]
  change execute k ⟨(), some invited⟩ _ = _
  rw [execute, data.deliver_state () k invited false true 2 1 add_index invitation_ready]
  change execute k ⟨(), some joined⟩ _ = _
  rw [execute, data.update_state () k joined false readyA]
  change execute k ⟨(), some first⟩ _ = _
  rw [execute, data.update_state () k first true readyB]
  change execute k ⟨(), some splitGroup⟩ _ = _
  rw [execute, data.deliver_state () k splitGroup false true 3 2 indexA toB]
  change execute k ⟨(), some deliveredA⟩ _ = _
  rw [execute, data.deliver_state () k deliveredA true false 1 3 indexB toA]
  rfl

def play : List (Request Bool) → Strategy Bool R
  | [] => .stop true
  | r :: rs => .ask r fun _ ↦ play rs

theorem finish (k : Nat) (ω : Draw) (w : Nat → Bool)
    (j : Nat) (s : Controller.State Bool Q × Nat) (rs : List (Request Bool)) :
    (data.controller.source.game.finish k ω w j s (play rs)).1.1 = execute k s.1.1 rs := by
  induction rs generalizing j s with
  | nil => rfl
  | cons r rs ih =>
    rw [play, Game.finish, execute]
    dsimp only
    rw [ih]
    cases r with
    | challenge | reveal =>
      rcases s with ⟨⟨⟨_, _ | _⟩, _⟩, _⟩ <;> cases w j <;> rfl
    | _ => rfl

theorem final (k : Nat) (ω : Draw) (w : Nat → Bool) :
    data.controller.final (fun _ ↦ play rounds) k w ω = merged.whole := by
  unfold Controller.final Game.finalState
  dsimp only
  rw [finish]
  exact congrArg data.sample (concurrent_execution k)

theorem remove_after (k : Nat) :
    let ans := data.controller.step k () ⟨(), some merged⟩ (.remove false true)
    ans.state.rank = 5 ∧ ans.state.index false 4 = some 4 := by
  have legal : (merged.tree false).Member false ∧ (merged.tree false).Member true := by
    rw [(converge false).2]
    exact ⟨merged_member false, merged_member true⟩
  dsimp only
  rw [data.remove_state () k merged false true legal (by decide)]
  have got := merged.index_publish_new (.remove false true) legal
  rw [show merged.count (Action.remove (P := suite) false true).author = 3 by
    rw [count_eq]; decide] at got
  exact ⟨(merged.publish_rank (.remove false true) legal).trans (by decide), got⟩

theorem snapshot_after :
    let ans := data.controller.step 2 () ⟨(), some merged⟩ (.compromise true)
    ans.seen = seen ∧ ans.reply = .snapshot (data.snapshot ⟨(), some merged⟩ 2 true) ∧
      (data.snapshot ⟨(), some merged⟩ 2 true).held.length ≤ 2 :=
  ⟨(converge true).1, rfl, data.snapshot_bound _ 2 true⟩

def current : Controller.State Bool Q := (⟨(), some merged⟩, ∅)

theorem readA : data.controller.read current false 3 = some (bits 18) := by
  have got := Controller.update_read (D := data.controller) (s := current) (u := false)
    (i := 2) (ctr := 3) (τ := tape 2) (by simp [current]) indexA (by decide) rfl
  change data.controller.read current false 3 =
    some (bits ((tape 2).key (merged.whole.net.materialize (merged.whole.net.dag.past 2)).depth))
    at got
  rw [before _ (.inl rfl), depth] at got
  exact got

theorem readB : data.controller.read current true 1 = some (bits 26) := by
  have got := Controller.update_read (D := data.controller) (s := current) (u := true)
    (i := 3) (ctr := 1) (τ := tape 3) (by simp [current]) indexB (by decide) rfl
  change data.controller.read current true 1 =
    some (bits ((tape 3).key (merged.whole.net.materialize (merged.whole.net.dag.past 3)).depth))
    at got
  rw [before _ (.inr rfl), depth] at got
  exact got

theorem challenge_and_reveal (ω : Draw) (b : Bool) :
    let firstRead := data.controller.transition 2 ω current 0 (.challenge false 3) b
    let secondRead := data.controller.transition 2 ω firstRead.state.1 1 (.reveal false 3) b
    firstRead.reply = .inr (some (if b then bits 18 else ω.2 0)) ∧
      secondRead.reply = .inr none := by
  dsimp only
  rw [(data.controller.challenge 2 ω current 0 false 3 b).2,
    (data.controller.challenge 2 ω current 0 false 3 b).1, readA]
  refine ⟨rfl, ?_⟩
  rw [(data.controller.reveal _ _ _ _ _ _ _).2,
    data.controller.read_spent (Controller.fetch_used readA)]

end Proofs.BeeKEM.Security.Live.Example
