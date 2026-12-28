module

public import Proofs.BeeKEM.Security.CostPosition
public import Proofs.BeeKEM.Security.LivePublicMask

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Exposed

open IdealSecret Live

variable {U Ω T : Type} {P : Suite} {n q i : Nat}

abbrev AnswerTo (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Reply U P)

abbrev Other (U : Type) (P : Suite) (n i : Nat) :=
  ∀ p : Public.Root U P, p.op - 1 ≠ i → Bits n

def zero : Bits n := fun _ ↦ false

def access (i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (p : Public.Root U P) : Request U → Option (Bool × AnswerTo U P n)
  | .challenge .. =>
    if sent = false ∧ p.op - 1 = i then some (true, .inr (some z))
    else
      let v := if p.op - 1 < i then t (p.op - 1) else Public.offTarget i zero other p
      some (sent, .inr (some v))
  | _ =>
    if sent = false ∧ p.op - 1 = i then none
    else some (sent, .inr (some (Public.offTarget i zero other p)))

def advance (i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (r : Request U) (a : Public.Frame U P) : Option (Bool × AnswerTo U P n) :=
  match a.reply with
  | .inl y => some (sent, .inl y)
  | .inr none => some (sent, .inr none)
  | .inr (some p) => access i t other z sent p r

theorem reading (i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (r : Request U) (j : Nat) (a : Public.Frame U P)
    (go : AnswerTo U P n → Public.Program U P n T) :
    let out := Public.offTarget i zero other
    Selected.finish i t sent (fun _ ↦ z) ((Public.reading r j a go).fill out) =
      (advance i t other z sent r a).bind (fun sy ↦
        Selected.finish i t sy.1 (fun _ ↦ z) ((go sy.2).fill out)) := by
  cases h : a.reply with
  | inl y => simp [Public.reading, advance, h]
  | inr value =>
    cases value with
    | none => simp [Public.reading, advance, h]
    | some p =>
      cases sent <;> by_cases hit : p.op - 1 = i <;> cases r <;>
        simp [Public.reading, advance, h, Public.Program.fill, access, Selected.finish,
          ReadTree.probe, ReadTree.eval, ReadTree.cut, hit]

variable [DecidableEq U] (I : Public.Inputs U P)

def replay (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) :
    Strategy U (AnswerTo U P n) → Tick (Option (Transcript U))
  | .stop b =>
    ⟨if sent then some ⟨Public.graph s, [], b, false⟩ else none, 3⟩
  | .ask r next =>
    let a := I.plain k s r
    match advance i t other z sent r a with
    | none => ⟨none, 12⟩
    | some sy =>
      let tail := replay k i t other z sy.1 a.state (next sy.2)
      ⟨tail.value.map (fun tr ↦ tr.record r a), tail.steps + 18⟩

theorem replay_value (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) (a : Strategy U (AnswerTo U P n))
    (j : Nat) (save : Transcript U → T) :
    (replay I k i t other z sent s a).value.map save =
      Selected.finish i t sent (fun _ ↦ z)
        ((I.script k s j save a).fill (Public.offTarget i zero other)) := by
  induction a generalizing sent s j save with
  | stop => cases sent <;> rfl
  | ask r next ih =>
    simp only [replay, Public.Inputs.script, reading]
    cases advance i t other z sent r (I.plain k s r) with
    | none => rfl
    | some p =>
      simp only [Option.map_map, Option.bind_some]
      exact ih _ _ _ _ _

def size (s : Option (Public.Group U P)) := s.elim 0 (fun g ↦ g.seen.card)

theorem issue_size (g : Public.Group U P) (u : U) (m : Message U P) :
    size (g.issue u m).state ≤ g.seen.card + 1 :=
  Finset.card_insert_le _ _

theorem deliver_size (g : Public.Group U P) (u : U) (c : Nat) (x : U) :
    size (g.deliver u c x).state = g.seen.card := by
  unfold Public.Group.deliver
  split
  · rfl
  · split_ifs <;> rfl

theorem process_size (k : Nat) (s : Option (Public.Group U P)) (r : Request U) :
    size (I.process k s r).state ≤ size s + 1 := by
  cases s with
  | none =>
    cases r with
    | create u others => cases others <;> exact Nat.le_succ _
    | _ => exact Nat.le_succ _
  | some g =>
    cases r with
    | add | remove | update =>
      rw [Public.Inputs.process]
      split
      · exact issue_size _ _ _
      · exact Nat.le_succ _
    | create u others => cases others <;> exact Nat.le_succ _
    | deliver u c x => exact (deliver_size g u c x).le.trans (Nat.le_succ _)
    | _ => exact Nat.le_succ _

theorem plain_size (k : Nat) (s : Public.State U P) (r : Request U) :
    size (I.plain k s r).state.1 ≤ size s.1 + 1 := by
  cases r with
  | challenge | reveal => exact Nat.le_succ _
  | _ => exact process_size I k s.1 _

theorem plain_view (k : Nat) (s : Public.State U P) (u : U) :
    (I.plain k s (.compromise u)).seen.card ≤ size s.1 := by
  rcases s with ⟨_ | g, _⟩
  · exact le_refl 0
  · exact Finset.card_le_card (g.sub u)

theorem replay_log (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) {a : Strategy U (AnswerTo U P n)} {l : Nat}
    (bound : a.Within l) (room : size s.1 + l ≤ q)
    {tr : Transcript U} (ok : (replay I k i t other z sent s a).value = some tr) :
    tr.log.length ≤ l ∧ ViewBound tr.log q := by
  induction a generalizing l sent s tr with
  | stop =>
    cases sent <;> simp [replay] at ok
    subst tr
    exact ⟨Nat.zero_le _, by simp [ViewBound]⟩
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      simp only [replay] at ok
      split at ok
      · contradiction
      · rename_i sy h
        obtain ⟨prev, tail, rfl⟩ := Option.map_eq_some_iff.mp ok
        have grow := plain_size I k s r
        obtain ⟨len, views⟩ := ih sy.2 sy.1 _ (bound _) (by omega) tail
        refine ⟨Nat.succ_le_succ len, ?_⟩
        intro u v mem
        rcases List.mem_cons.mp mem with eq | old
        · cases r <;> simp [Request.record] at eq
          obtain ⟨rfl, rfl⟩ := eq
          exact (plain_view I k s _).trans (by omega)
        · exact views _ _ old

theorem replay_steps (k i : Nat) (t : Nat → Bits n) (other : Other U P n i) (z : Bits n)
    (sent : Bool) (s : Public.State U P) {a : Strategy U (AnswerTo U P n)}
    (bound : a.Within q) : (replay I k i t other z sent s a).steps ≤ 18 * q + 3 := by
  induction a generalizing q sent s with
  | stop => exact Nat.add_le_add_right (Nat.zero_le (18 * q)) 3
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [replay]
      split
      · exact (show 12 ≤ 18 * (q + 1) + 3 from by omega)
      · exact (Nat.add_le_add_right (ih _ _ _ (bound _)) 18).trans (by omega)

variable (A : Game.Player U (AnswerTo U P n))

def run (k i : Nat) (p : Position.Prefix (Bits n) q) (other : Other U P n i) (z : Bits n) :
    Tick (Option (Transcript U)) :=
  let execution := replay I k i (Selected.internal p) other z false (none, ∅)
    (A (.inl (.ready I.initial)))
  ⟨execution.value, execution.steps + 3⟩

theorem run_value (k i : Nat) (p : Position.Prefix (Bits n) q)
    (other : Other U P n i) (z : Bits n) :
    (run I A k i p other z).value =
    (((I.tree A k).fill (Public.offTarget i zero other)).continuation i
      (Selected.internal p)).map (fun next ↦ next z) := by
  simpa only [Option.map_id_fun, id_eq, Selected.finish, Bool.false_eq_true, ite_false,
    ReadTree.continuation, Option.map_map, Function.comp_def] using!
    replay_value I k i (Selected.internal p) other z false (none, ∅)
      (A (.inl (.ready I.initial))) 0 id

def program (k i : Nat) (p : Position.Prefix (Bits n) q)
    (other : Other U P n i) (z : Bits n) : Tick Bool :=
  if i < q then
    let experiment := run I A k i p other z
    let accept := Selected.post k experiment.value
    ⟨accept.value, experiment.steps + accept.steps + 2⟩
  else ⟨false, 2⟩

theorem program_iff (k i : Nat) (p : Position.Prefix (Bits n) q)
    (other : Other U P n i) (z : Bits n) :
    (program I A k i p other z).value = true ↔ i < q ∧
      Public.accept k z (((I.tree A k).fill (Public.offTarget i zero other)).continuation i
        (Selected.internal p)) := by
  by_cases hi : i < q
  · simp only [program, hi, ite_true, true_and, run_value]
    cases ((I.tree A k).fill (Public.offTarget i zero other)).continuation i
      (Selected.internal p) with
    | none => simp [Public.accept, Selected.post]
    | some next => simp [Public.accept, Selected.post_iff]
  · simp [program, hi]

def programBound (q : Nat) := 18 * q + 6 + (checkBound q q + 2) + 2

variable {A}

theorem program_steps (hA : Game.QueryBound A q) (k i : Nat)
    (p : Position.Prefix (Bits n) q) (other : Other U P n i) (z : Bits n) :
    (program I A k i p other z).steps ≤ programBound q := by
  simp only [program, run, programBound]
  split
  · have first := replay_steps I k i (Selected.internal p) other z false (none, ∅)
      (hA (.inl (.ready I.initial)))
    have complete (tr : Transcript U) := replay_log I k i (Selected.internal p) other z false
      (none, ∅) (hA (.inl (.ready I.initial))) (q := q) (Nat.zero_add q).le (tr := tr)
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right first 3)
      (Selected.post_steps complete)) 2
  · exact (show 2 ≤ _ from by omega)

theorem program_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ programBound (q z)) :=
  ((((PolyBound.const 18).mul hq).add (PolyBound.const 6)).add
    ((check_poly hq hq).add (PolyBound.const 2))).add (PolyBound.const 2)

section Live

variable (L : Live.Data U Ω P n) (A : Game.Player U (AnswerTo U P n))

theorem live_iff (x : Ω) (k i : Nat) (p : Position.Prefix (Bits n) q) (z : Bits n) :
    (program (L.publicInputs x) A k i p (fun root _ ↦ L.rootOutput x root) z).value = true ↔
      i < q ∧ Public.accept k z ((L.controller.tree A k x).continuation i
        (Selected.internal p)) := by
  rw [program_iff, Public.offTarget_eq, L.public_continuation_accept]

theorem live_trial (k : Nat) (b : Bool) (coin : Selected.Coins Ω n q) (z : Bits n)
    (wire : ∀ real, (L.controller.tree A k coin.2.1.1).value coin.1
      (Selected.internal coin.2.1.2) = some real → z = if b then real else coin.2.2) :
    (program (L.publicInputs coin.2.1.1) A k coin.1 coin.2.1.2
      (fun root _ ↦ L.rootOutput coin.2.1.1 root) z).value = true ↔
    coin ∈ Position.trial (L.controller.tree A k) (Game.Accept k true) q b := by
  rw [live_iff, ← Selected.trial_iff]
  by_cases hi : coin.1 < q
  · simp only [hi, true_and, Selected.trial, Selected.program, ite_true,
      Selected.simulate_output, ReadTree.continuation]
    unfold ReadTree.value at wire
    cases h : (L.controller.tree A k coin.2.1.1).probe coin.1 (Selected.internal coin.2.1.2) with
    | none => simp [Public.accept, Selected.post]
    | some pair =>
      have eq := wire pair.1 (by simp [h])
      simp [Public.accept, Selected.post_iff, eq, Selected.handshake]
  · simp [Selected.trial, Selected.program, hi]

theorem ideal_trial (k : Nat) (coin : Selected.Coins Ω n q) :
    (program (L.publicInputs coin.2.1.1) A k coin.1 coin.2.1.2
      (fun root _ ↦ L.rootOutput coin.2.1.1 root) coin.2.2).value = true ↔
    coin ∈ Position.trial (L.controller.tree A k) (Game.Accept k true) q false :=
  live_trial L A k false coin coin.2.2 (fun _ _ ↦ rfl)

end Live

theorem uniform_time {P : Nat → Suite} {bits q u : Nat → Nat}
    (A : ∀ m, Game.Player U (AnswerTo U (P m) (bits m)))
    (hA : ∀ m, Game.QueryBound (A m) (q m)) (hq : PolyBound q) (hu : PolyBound u) :
    ∃ budget, PolyBound budget ∧ ∀ m (I : Public.Inputs U (P m)) k i
        (p : Position.Prefix (Bits (bits m)) (q m)) (other : Other U (P m) (bits m) i) z,
      (program I (A m) k i p other z).steps * u m ≤ budget m :=
  ⟨_, (program_poly hq).mul hu, fun m I k i p other z ↦
    Nat.mul_le_mul_right _ (program_steps I (hA m) k i p other z)⟩

end Proofs.BeeKEM.Security.Cost.Exposed
