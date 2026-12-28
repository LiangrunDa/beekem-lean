module

public import Proofs.BeeKEM.Security.GeneralSeriesRecovered
public import Proofs.BeeKEM.Security.LiveForkTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Series.Recovery

open IdealSecret

variable {P : Suite} {n : Nat} (I : Public.Inputs Bool P) (k : Nat)

def received := (Fork.staged I).receive false 3 (Fork.seenB I)
def root : Public.Root Bool P := ⟨false, 4, (received I).tree false⟩
def update : Message Bool P :=
  .update false (I.patch false 4 (root I).tree) ((root I).tree.direct false)
def finalGroup := (received I).publish false (update I)
def entry : Entry Bool P := (finalGroup I).entry 4

theorem inbox : (received I).inbox false = Fork.seen := Fork.receivedA I

theorem snapshot_step :
    I.plain k (some (Pair.joined I), ∅) (.compromise true) =
      ⟨(some (Pair.joined I), ∅), .inl (.snapshot (I.snapshot (some (Pair.joined I)) k true)),
        0, {1}, false⟩ := by
  have view : (Pair.joined I).inbox true = {1} := Finset.empty_union _
  change Answer.mk _ _ 0 ((Pair.joined I).inbox true) false = _
  rw [view]
  rfl

theorem received_step :
    I.plain k (some (Fork.staged I), ∅) (.deliver true 1 false) =
      ⟨(some (received I), ∅), .inl (.delivered 3), 3, Fork.seen, false⟩ := by
  have ready : (Fork.staged I).ready false 3 = true := Fork.readyA I
  have step : (Fork.staged I).deliver true 1 false =
      ⟨some (received I), .delivered 3, 3, Fork.seen, false⟩ := by
    rw [Public.Group.deliver, Fork.indexB]
    dsimp only
    rw [dite_eq_left (Fork.seenB I), ite_eq_left ready]
    exact congrArg (fun s ↦ Answer.mk (some (received I)) (Reply.delivered 3) 3 s false)
      (inbox I)
  simp only [Public.Inputs.plain, Public.Inputs.process, step]

theorem count : (received I).count false = 3 := by
  have prev : (received I).seen.filter (fun i ↦ (received I).author i = false) = {2, 1} := by
    change Finset.filter _ ({3, 2, 1} : View) = _
    simp only [Finset.filter_insert, Finset.filter_singleton]
    rfl
  rw [Public.Group.count, Public.Group.sent, prev, List.length_reverse, Finset.length_sort]
  rfl

theorem update_step :
    I.plain k (some (received I), ∅) (.update false) =
      ⟨(some (finalGroup I), ∅), .inl (.published 4 (entry I)), 4, insert 4 Fork.seen, false⟩ := by
  have active : ((received I).tree false).Member false := by
    rw [Public.Group.tree, inbox]
    exact Fork.merged_member I false
  have step : I.process k (some (received I)) (.update false) =
      (received I).issue false (update I) := by
    rw [Public.Inputs.process, ite_eq_left (Option.isSome_iff_exists.mpr active)]
    rfl
  simp only [Public.Inputs.plain, step, Public.Group.issue, count]
  rfl

theorem index : (finalGroup I).index false 4 = some 4 := by
  have events : (finalGroup I).seen.filter (fun i ↦ (finalGroup I).author i = false) =
      {4, 2, 1} := by
    change Finset.filter _ ({4, 3, 2, 1} : View) = _
    simp only [Finset.filter_insert, Finset.filter_singleton]
    rfl
  have sent : (finalGroup I).sent false = [1, 2, 4] := by
    rw [Public.Group.sent, events, Finset.sort_insert _ (by simp) (by decide),
      Finset.sort_insert _ (by simp) (by decide), Finset.sort_singleton]
    rfl
  rw [Public.Group.index, sent]
  rfl

theorem past : (finalGroup I).net.dag.past 4 = Fork.seen :=
  inbox I

theorem earlier : (finalGroup I).net.materialize Fork.seen = (root I).tree := by
  have old := ((received I).unchanged false (update I)).materialize
  change (finalGroup I).net.materialize Fork.seen = (received I).net.materialize Fork.seen at old
  change _ = (received I).net.materialize ((received I).inbox false)
  rw [inbox, old]

theorem concurrent : Concurrent (finalGroup I).net.dag 2 3 := by
  have prev : Unchanged (Fork.staged I).net (finalGroup I).net Fork.seen :=
    (received I).unchanged false (update I)
  rw [Concurrent, prev.past 2 (by decide), prev.past 3 (by decide), Fork.staged_graph]
  exact Fork.concurrent

theorem challenge_step :
    I.plain k (some (finalGroup I), ∅) (.challenge false 4) =
      ⟨(some (finalGroup I), {(false, 4)}), .inr (some (root I)), 4, insert 4 Fork.seen, false⟩ := by
  have read : (finalGroup I).root false 4 = some (root I) := by
    rw [Public.Group.root, index, Option.bind_some, past, earlier]
    rfl
  simp only [Public.Inputs.plain, Public.fetch, Public.read, Finset.notMem_empty,
    ↓reduceIte, Option.bind_some, read, index]
  rfl

def log : List (Query Bool) :=
  [.create false 0, .add false true 1, .deliver false 2 true, .compromise true {1},
    .update false 2, .update true 3, .deliver true 1 false, .update false 4,
    .challenge false 4 4]

theorem safe (dag : DAG) : BeePred dag k log := by
  intro a ctr e _ x seen hx i hi
  simp only [log, List.mem_cons, List.not_mem_nil, reduceCtorEq, Query.compromise.injEq,
    or_false, false_or] at hx
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨mem, update⟩ := ctou_seen hi
  obtain rfl := Finset.mem_singleton.mp mem
  simp [IsUpdate, log] at update

variable (guess : Fork.Judge P n)

def result (z : Bits n) : Transcript Bool :=
  let history : Fork.History P n :=
    [.inl (.ready I.initial), .inl (.created false (I.initial false)),
      .inl (.published 2 (Pair.inviteMessage I)), .inl (.delivered 1),
      .inl (.snapshot (I.snapshot (some (Pair.joined I)) k true)),
      .inl (.published 3 (Pair.updateMessage I)), .inl (.published 1 (Fork.entryB I)),
      .inl (.delivered 3), .inl (.published 4 (entry I)), .inr (some z)]
  ⟨(finalGroup I).net.dag, log, guess history, false⟩

theorem program :
    I.tree (player (recovered guess)) k =
      .ask (root I) 0 fun z ↦ .stop (result I k guess z) := by
  simp only [Public.Inputs.tree, player, recovered, Public.Inputs.script, Pair.create_step,
    Pair.add_step, Pair.deliver_step, snapshot_step, Pair.update_step, Fork.publish_step,
    received_step, update_step, challenge_step, Public.reading,
    show gotPeer false (.deliver true 1 false)
      (.inl (.delivered 3) : Pair.Response P n) = true by rfl, ↓reduceIte]
  rfl

variable {Ω : Type} (D : Data Bool Ω P n) (ω : Ω) (t : Nat → Bits n) (w : Nat → Bool)

theorem target : D.targetRoot ω k (player (recovered guess)) 3 t =
    some (root (D.publicInputs ω)) := by
  rw [Data.targetRoot, program]
  rfl

theorem run : Public.visible (D.controller.source.game.run (player (recovered guess)) k w (ω, t)) =
    result (D.publicInputs ω) k guess
      (if w 0 then D.rootOutput ω (root (D.publicInputs ω)) else t 0) := by
  rw [← D.controller.tree_eval k ω (player (recovered guess)) t w,
    ← Public.mapResult_eval Public.visible, ← D.tree_project, program]
  rfl

theorem of_visible (tr : Transcript Bool) (z : Bits n)
    (eq : Public.visible tr = result I k guess z) :
    BeePred tr.dag k tr.log ∧ tr.log = log ∧ Concurrent tr.dag 2 3 ∧
      tr.dag.past 4 = Fork.seen ∧ challengeCount tr.log = 1 := by
  have dag : tr.dag = (finalGroup I).net.dag := congrArg Transcript.dag eq
  have calls : tr.log = log := congrArg Transcript.log eq
  rw [dag, calls]
  exact ⟨safe _ _, rfl, concurrent _, past _, rfl⟩

theorem run_safe :
    let tr := D.controller.source.game.run (player (recovered guess)) k w (ω, t)
    BeePred tr.dag k tr.log ∧ tr.log = log ∧ Concurrent tr.dag 2 3 ∧
      tr.dag.past 4 = Fork.seen ∧ challengeCount tr.log = 1 :=
  of_visible (D.publicInputs ω) k guess _ _ (run k guess D ω t w)

end Proofs.BeeKEM.Security.Live.Series.Recovery
