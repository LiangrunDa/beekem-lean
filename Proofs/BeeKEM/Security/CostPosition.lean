module

public import Proofs.BeeKEM.Security.CostPositionRun
public import Proofs.BeeKEM.Security.PositionUniform
public import Proofs.BeeKEM.Security.LiveNumbered

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Selected

open IdealSecret Controller MeasureTheory

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n q i k : Nat}
  {rank : S → Nat} {D : Controller U Ω S R P n} {A : Game.Player U (Reply n R)}

def post (k : Nat) : Option (Transcript U) → Tick Bool
  | none => ⟨false, 1⟩
  | some tr => (check tr.dag k tr.log).both ⟨tr.guess, 1⟩

theorem post_iff (k : Nat) (tr : Transcript U) :
    (post k (some tr)).value = true ↔ Game.Accept k true tr := by
  simp [post, check_iff, Game.Accept]

theorem post_steps {out : Option (Transcript U)}
    (complete : ∀ tr, out = some tr → tr.log.length ≤ q ∧ ViewBound tr.log q) :
    (post k out).steps ≤ checkBound q q + 2 := by
  cases out with
  | none => exact (show 1 ≤ checkBound q q + 2 from by omega)
  | some tr =>
    obtain ⟨len, views⟩ := complete _ rfl
    exact Nat.add_le_add_right (Nat.add_le_add_right (check_steps len views) 1) 1

def internal (p : Position.Prefix (Bits n) q) := Position.extend p (fun _ ↦ false)

theorem internal_prefix (p : Position.Prefix (Bits n) q) (y : Bits n) (hi : i < q) :
    ∀ j < i, internal p j = Position.extend p y j := by
  intro j hj
  simp [internal, Position.extend, hj.trans hi]

variable (D A)

def program (k i : Nat) (x : Ω) (p : Position.Prefix (Bits n) q)
    (answer : Bits n → Bits n) : Tick Bool :=
  if i < q then
    let z := simulate D A k i (internal p) answer x
    let accept := post k z.value.output
    ⟨accept.value, z.steps + accept.steps + 2⟩
  else ⟨false, 2⟩

def handshake (b : Bool) (candidate real : Bits n) : Bits n :=
  if b then real else candidate

abbrev Coins (Ω : Type) (n q : Nat) :=
  Nat × (Ω × Position.Prefix (Bits n) q) × Bits n

def trial (k q : Nat) (b : Bool) (z : Coins Ω n q) : Tick Bool :=
  let out := program D A k z.1 z.2.1.1 z.2.1.2 (handshake b z.2.2)
  ⟨out.value, out.steps + q + 3⟩

theorem trial_iff (k q : Nat) (b : Bool) (z : Coins Ω n q) :
    (trial D A k q b z).value = true ↔
      z ∈ Position.trial (D.tree A k) (Game.Accept k true) q b := by
  simp only [trial, program, Position.trial, Position.single, Set.mem_ofPred_eq]
  split
  · rename_i hi
    have same := (D.tree A k z.2.1.1).probe_prefix (internal_prefix z.2.1.2 z.2.2 hi)
    simp only [hi, true_and, simulate_output, same]
    cases (D.tree A k z.2.1.1).probe z.1 (Position.extend z.2.1.2 z.2.2) with
    | none => simp [post, Position.observe]
    | some p => exact post_iff _ _
  · rename_i hi
    simp [hi]

theorem trial_event (k q : Nat) (b : Bool) :
    {z | (trial D A k q b z).value = true} =
      Position.trial (D.tree A k) (Game.Accept k true) q b :=
  Set.ext (trial_iff D A _ _ _)

variable {D A}

def trialBound (q : Nat) :=
  simulationBound q + (checkBound q q + 2) + 2 + q + 3

theorem trial_steps (num : D.Numbered rank) (views : Shows D k) (hA : Game.QueryBound A q)
    (b : Bool) (z : Coins Ω n q) : (trial D A k q b z).steps ≤ trialBound q := by
  simp only [trial, program, trialBound]
  split
  · have h := simulate_valid num views hA z.1 (internal z.2.1.2) (handshake b z.2.2) z.2.1.1
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add h.2.2.2.2 (post_steps h.2.2.2.1)) 2) q) 3
  · exact (show 2 + q + 3 ≤ _ from by omega)

theorem trial_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ trialBound (q z)) :=
  ((((simulation_poly hq).add ((check_poly hq hq).add (PolyBound.const 2))).add
    (PolyBound.const 2)).add hq).add (PolyBound.const 3)

section Probability

variable [MeasurableSpace Ω] (μ : Measure Ω)

noncomputable def prob (D : Controller U Ω S R P n) (A : Game.Player U (Reply n R))
    (k q : Nat) (b : Bool) : ℝ :=
  ((Position.draw q).prod (Position.finiteLaw μ (uniform n) q)).real
    {z | (trial D A k q b z).value = true}

theorem prob_eq (k q : Nat) (b : Bool) :
    prob μ D A k q b = Position.prob μ (uniform n) (D.tree A k) (Game.Accept k true) q b := by
  rw [prob, trial_event]
  rfl

variable [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ]

theorem signed (num : D.Numbered rank) (hA : Game.QueryBound A q) (k : Nat) :
    let m := SingleChallenge.law μ (uniform n)
    D.source.game.outputProb m A k true (fun _ ↦ true) -
      D.source.game.outputProb m A k true (fun _ ↦ false) =
      (q : ℝ) * (prob μ D A k q true - prob μ D A k q false) := by
  rw [prob_eq, prob_eq]
  exact num.signed μ hA (Game.Accept k true) k

theorem identity (num : D.Numbered rank) (hA : Game.QueryBound A q) (k : Nat) :
    D.source.game.ki (SingleChallenge.law μ (uniform n)) A k =
      (q : ℝ) * |prob μ D A k q true - prob μ D A k q false| := by
  rw [prob_eq, prob_eq]
  exact num.identity μ hA k

end Probability

theorem execute_views (num : D.Numbered rank) (views : Shows D k)
    (x : Ω) (t : Nat → Bits n) (w : Nat → Bool) (j : Nat) (s : State U S)
    {a : Strategy U (Reply n R)} {l : Nat} (bound : a.Within l)
    (remaining : rank s.1 + l ≤ q + 1) :
    ViewBound (D.source.game.execute k (x,t) w j (s,j) a).log q := by
  induction a generalizing l j s with
  | stop => simp [Game.execute, ViewBound]
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have grow := (num.next k x s r).1
      have size : (D.sample s.1).seen.card ≤ q := seen_card num (by omega)
      obtain ⟨state, entry, _⟩ := D.plain_record k x s j t w r
      unfold Controller.transition at state entry
      intro u v mem
      simp only [Game.execute, Transcript.record, List.mem_cons, state, entry] at mem
      rcases mem with h | h
      · cases r <;> simp [Request.record] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (Finset.card_le_card (views _ _ _)).trans size
      · exact ih _ _ _ (bound _) (by omega) _ _ h

theorem run_views (num : D.Numbered rank) (views : Shows D k) (hA : Game.QueryBound A q)
    (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n)) :
    ViewBound (D.source.game.run A k w ω).log q := by
  apply execute_views num views ω.1 ω.2 w 0 ((D.init k ω.1).1, ∅) (hA _)
  exact (Nat.add_le_add_right (num.initial k ω.1) q).trans_eq (Nat.add_comm 1 q)

section Live

variable (L : Live.Data U Ω P n)
  {B : Game.Player U (Reply n (Live.Reply U P))}

theorem live_shows (k : Nat) : Shows L.controller k := by
  intro x s u
  rw [L.compromise]
  change s.inbox u ⊆ (L.sample s).seen
  rcases s with ⟨seed, _ | g⟩
  · exact Finset.empty_subset _
  · exact g.sub u

theorem live_views (hB : Game.QueryBound B q) (k : Nat) (w : Nat → Bool)
    (ω : SingleChallenge.Coins Ω (Bits n)) :
    ViewBound (L.controller.source.game.run B k w ω).log q :=
  run_views L.numbered (live_shows L k) hB w ω

theorem live_steps (hB : Game.QueryBound B q) (k : Nat) (b : Bool) (z : Coins Ω n q) :
    (trial L.controller B k q b z).steps ≤ trialBound q :=
  trial_steps L.numbered (live_shows L k) hB b z

theorem live_identity [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hB : Game.QueryBound B q) (k : Nat) :
    L.controller.source.game.ki (SingleChallenge.law μ (uniform n)) B k =
      (q : ℝ) * |prob μ L.controller B k q true - prob μ L.controller B k q false| :=
  identity μ L.numbered hB k

end Live

theorem live_uniform_time {Ω : Nat → Type} {P : Nat → Suite} {bits q u : Nat → Nat}
    (L : ∀ z, Live.Data U (Ω z) (P z) (bits z))
    (B : ∀ z, Game.Player U (Reply (bits z) (Live.Reply U (P z))))
    (hB : ∀ z, Game.QueryBound (B z) (q z)) (hq : PolyBound q) (hu : PolyBound u) :
    ∃ budget, PolyBound budget ∧ ∀ z k b (ω : Coins (Ω z) (bits z) (q z)),
      (trial (L z).controller (B z) k (q z) b ω).steps * u z ≤ budget z :=
  ⟨_, (trial_poly hq).mul hu, fun z k b ω ↦
    Nat.mul_le_mul_right (u z) (live_steps (L z) (hB z) k b ω)⟩

end Proofs.BeeKEM.Security.Cost.Selected
