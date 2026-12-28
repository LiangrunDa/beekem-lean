module

public import Proofs.BeeKEM.Security.CostGuess
public import Proofs.BeeKEM.Security.OneObservation

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.One

open OneSession IdealSecret
open SessionExample (Phase graph)

variable {P : Suite} {n q : Nat}

abbrev Hit := Option (Nat × Transcript Unit)

def choose (i : Nat) (h : Hit) : Option (Transcript Unit) :=
  h.bind fun p ↦ if p.1 = i then some p.2 else none

def save (r : Request Unit) (a : Answer Phase (Response P n)) (h : Hit) : Hit :=
  h.map fun p ↦ (p.1, p.2.record r a)

theorem choose_save (i : Nat) (r : Request Unit) (a : Answer Phase (Response P n))
    (h : Hit) :
    choose i (save r a h) = (choose i h).map (fun tr ↦ tr.record r a) := by
  rcases h with _ | ⟨j, tr⟩
  · rfl
  · by_cases hj : j = i <;> simp [choose, save, hj]

def loop (v : Version P) (z : Bits n) (j : Nat) (s : Phase) (picked : Option Nat) :
    Strategy Unit (Response P n) → Tick Hit
  | .stop b => ⟨picked.map (fun i ↦ (i, ⟨graph, [], b, false⟩)), 3⟩
  | .ask r next =>
    let hit := picked.isNone && takes s r
    if hit ∧ r.cost = 0 then ⟨none, 8⟩
    else
      let a := publicStep v s (if hit then some z else none) r
      let tag := if hit then some j else picked
      let tail := loop v z (j + r.cost) a.state tag (next a.reply)
      ⟨save r a tail.value, tail.steps + 22⟩

def allowed (i j : Nat) : Option Nat → Bool
  | none => decide (j ≤ i)
  | some e => decide (e = i)

theorem loop_choice (v : Version P) (z : Bits n) (i j : Nat) (s : Phase)
    (picked : Option Nat) (a : Strategy Unit (Response P n))
    (past : ∀ e, picked = some e → e < j) :
    choose i (loop v z j s picked a).value =
      if allowed i j picked then OneSession.replay v z i j s a else none := by
  induction a generalizing j s picked with
  | stop b =>
    cases picked with
    | none =>
      by_cases h : j ≤ i
      · simp [loop, allowed, h, OneSession.replay, Nat.not_lt.mpr h, choose]
      · simp [loop, allowed, h, choose]
    | some e =>
      have before := past e rfl
      by_cases h : e = i
      · subst i
        simp [loop, allowed, choose, OneSession.replay, before]
      · simp [loop, allowed, choose, h]
  | ask r next ih =>
    cases picked with
    | some e =>
      have before := past e rfl
      simp only [loop, Option.isNone, Bool.false_and, Bool.false_eq_true, false_and, ite_false,
        choose_save]
      rw [ih _ _ _ _ (by intro b eq; cases eq; omega)]
      by_cases h : e = i
      · subst i
        simp [allowed, OneSession.replay, before, before.ne']
      · simp [allowed, h]
    | none =>
      have cost : r.cost = 0 ∨ r.cost = 1 := by cases r <;> simp [Request.cost]
      cases valid : takes s r with
      | true =>
        rcases cost with h | h
        · simp only [loop, Option.isNone, Bool.true_and, valid, h, and_self, ite_true]
          simp [choose, allowed, OneSession.replay, valid, h]
          omega
        · simp only [loop, Option.isNone, Bool.true_and, valid, true_and,
            show r.cost ≠ 0 by omega, ite_false, ite_true, choose_save]
          rw [ih _ _ _ _ (by intro b eq; cases eq; omega)]
          by_cases eq : j = i
          · subst i
            simp [allowed, OneSession.replay, valid, h]
          · by_cases prior : j ≤ i
            · have late : ¬ i < j + r.cost := by omega
              simp [allowed, OneSession.replay, valid, eq, prior, Nat.not_lt.mpr prior, late]
            · simp [allowed, eq, prior]
      | false =>
        simp only [loop, Option.isNone, Bool.true_and, valid, Bool.false_eq_true, false_and,
          ite_false, choose_save]
        rw [ih _ _ _ _ (by simp)]
        by_cases later : j + r.cost ≤ i
        · have hj : j ≤ i := by omega
          have guard : ¬ (j = i ∧ r.cost ≠ 0) := by omega
          simp [allowed, OneSession.replay, valid, later, hj, Nat.not_lt.mpr later, guard]
        · by_cases hj : j ≤ i
          · simp [allowed, OneSession.replay, valid, later, hj, Nat.not_lt.mpr hj, Nat.lt_of_not_ge later]
          · simp [allowed, later, hj]

theorem project (v : Version P) (z : Bits n) (i : Nat) (a : Strategy Unit (Response P n)) :
    choose i (loop v z 0 .ready none a).value = OneSession.replay v z i 0 .ready a := by
  simpa [allowed] using loop_choice v z i 0 .ready none a (by simp)

theorem loop_steps (v : Version P) (z : Bits n) (j : Nat) (s : Phase) (picked : Option Nat)
    {a : Strategy Unit (Response P n)} (h : a.Within q) :
    (loop v z j s picked a).steps ≤ 22 * q + 3 := by
  induction a generalizing j s picked q with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [loop]
      split
      · exact (show 8 ≤ _ from by omega)
      · exact (Nat.add_le_add_right (ih _ _ _ _ (h _)) 22).trans (by omega)

theorem loop_length (v : Version P) (z : Bits n) (j : Nat) (s : Phase) (picked : Option Nat)
    {a : Strategy Unit (Response P n)} (h : a.Within q) {found : Nat × Transcript Unit}
    (ok : (loop v z j s picked a).value = some found) :
    found.2.log.length ≤ q := by
  induction a generalizing j s picked q found with
  | stop =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Nat.zero_le _
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [loop] at ok
      split at ok
      · contradiction
      · obtain ⟨_, good, rfl⟩ := Option.map_eq_some_iff.mp ok
        exact Nat.succ_le_succ (ih _ _ _ _ (h _) good)

theorem every_all {α : Type} (xs : List α) (f : α → Tick Bool) :
    (every xs f).value = xs.all (fun x ↦ (f x).value) := by
  rw [Bool.eq_iff_iff, every_true, List.all_eq_true]

def triples (k : Nat) (qs : List (Query Unit)) : Tick Bool :=
  let us := ids qs
  let validated := every qs fun
    | .challenge _ _ c => (every qs fun
      | .compromise _ seen => (every us.value fun o ↦
        ⟨decide (o ∈ seen → k = 1 ∧ c ≠ o), 5⟩).map id
      | _ => ⟨true, 1⟩).map id
    | _ => ⟨true, 1⟩
  ⟨validated.value, us.steps + validated.steps⟩

theorem triples_value (k : Nat) (qs : List (Query Unit)) :
    (triples k qs).value = OneSession.checkLog k qs := by
  simp only [triples, ids_value, every_all, OneSession.checkLog, Tick.map, id]
  congr 1
  funext a
  cases a <;> try rfl
  dsimp only
  congr 1
  funext b
  cases b <;> rfl

def triplesBound (q : Nat) :=
  scanBound q 1 + scanBound q (scanBound q (scanBound q 5 + 1) + 1)

theorem triples_steps {qs : List (Query Unit)} (k : Nat) (len : qs.length ≤ q) :
    (triples k qs).steps ≤ triplesBound q := by
  have size : (ids qs).value.length ≤ q := (collect_length _ _).trans len
  apply Nat.add_le_add (ids_steps len)
  apply every_steps len
  intro a _
  cases a <;> try exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.succ_le_succ
  apply every_steps len
  intro b _
  cases b <;> try exact Nat.succ_le_succ (Nat.zero_le _)
  exact Nat.succ_le_succ (every_steps size (fun _ _ ↦ le_refl _))

theorem triples_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ triplesBound (q z)) :=
  let one := PolyBound.const 1
  let inner := (scan_poly hq (PolyBound.const 5)).add one
  (scan_poly hq one).add (scan_poly hq ((scan_poly hq inner).add one))

def scored (k : Nat) : Option (Transcript Unit) → Bool
  | none => false
  | some tr => OneSession.checkLog k tr.log && tr.guess

def conclude (c k : Nat) : Hit → Tick Bool
  | none => ⟨false, 1⟩
  | some (i, tr) =>
    if i < c then (triples k tr.log).both ⟨tr.guess, 2⟩ else ⟨false, 2⟩

theorem conclude_iff (c k : Nat) (h : Hit) :
    (conclude c k h).value = true ↔ ∃ i < c, scored k (choose i h) = true := by
  rcases h with _ | ⟨j, tr⟩
  · simp [conclude, scored, choose]
  · constructor
    · intro ok
      rw [conclude] at ok
      split at ok
      · refine ⟨j, by assumption, ?_⟩
        simpa [choose, scored, triples_value] using ok
      · contradiction
    · rintro ⟨i, hi, ok⟩
      by_cases eq : j = i
      · subst j
        simpa [conclude, hi, triples_value, scored, choose] using ok
      · simp [choose, eq, scored] at ok

theorem conclude_steps (c k : Nat) (h : Hit)
    (len : ∀ found, h = some found → found.2.log.length ≤ q) :
    (conclude c k h).steps ≤ triplesBound q + 3 := by
  rcases h with _ | ⟨j, tr⟩
  · exact (show 1 ≤ _ from by omega)
  · rw [conclude]
    split
    · exact Nat.add_le_add_right (Nat.add_le_add_right (triples_steps k (len _ rfl)) 2) 1
    · exact (show 2 ≤ _ from by omega)

def observe (A : Player P n) (c k : Nat) (pk : P.PK) (v : Version P) (z : Bits n) : Tick Bool :=
  let session := loop v z 0 .ready none (A (.inl (some pk, none)))
  let checked := conclude c k session.value
  ⟨checked.value, session.steps + checked.steps + 3⟩

theorem observe_value (A : Player P n) (c k : Nat) (pk : P.PK) (v : Version P) (z : Bits n) :
    (observe A c k pk v z).value = OneSession.observe A c k pk v z := by
  rw [Bool.eq_iff_iff]
  simp only [observe, conclude_iff, project, OneSession.observe, List.any_eq_true, List.mem_range]
  rfl

def observeBound (q : Nat) := 22 * q + 3 + (triplesBound q + 3) + 3

theorem observe_steps {A : Player P n} (hA : Game.QueryBound A q)
    (c k : Nat) (pk : P.PK) (v : Version P) (z : Bits n) :
    (observe A c k pk v z).steps ≤ observeBound q := by
  let initial : Response P n := .inl (some pk, none)
  exact Nat.add_le_add_right (Nat.add_le_add (loop_steps v z 0 .ready none (hA initial))
    (conclude_steps c k _ (fun _ ok ↦ loop_length v z 0 .ready none (hA initial) ok))) 3

theorem observe_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ observeBound (q z)) :=
  let three := PolyBound.const 3
  ((((PolyBound.const 22).mul hq).add three).add ((triples_poly hq).add three)).add three

end Proofs.BeeKEM.Security.Cost.One
