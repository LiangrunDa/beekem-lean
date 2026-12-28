module

public import Proofs.BeeKEM.Security.CostPositionRoute
public import Proofs.BeeKEM.Security.CostPredicate

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Selected

open Controller IdealSecret

variable {U Ω S R T : Type} {P : Suite} {n i q l k : Nat}

structure Audit (U : Type) where
  output : Option (Transcript U)
  consumed : List Nat
  calls : Nat
  requests : Nat

def abort : Tick (Audit U) := ⟨⟨none, [], 0, 0⟩, 1⟩

def resume (next : Bool → Reply n R → Tick (Audit U)) :
    Option (Bool × Reply n R) → Tick (Audit U)
  | none => abort
  | some (done, y) => next done y

def record (r : Request U) (a : Answer (State U S) (Reply n R)) (cost : Nat)
    (d : Route n R) (tail : Tick (Audit U)) : Tick (Audit U) :=
  let z := tail.value
  ⟨⟨z.output.map (fun tr ↦ tr.record r a), d.touch.toList ++ z.consumed,
     d.calls + z.calls, z.requests + 1⟩, tail.steps + cost + 18 + d.calls⟩

variable [DecidableEq U] (D : Controller U Ω S R P n)

def drive (k : Nat) (x : Ω) (i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n)
    (sent : Bool) (s : State U S) : Strategy U (Reply n R) → Tick (Audit U)
  | .stop b =>
    let out := if sent then some (⟨D.source.graph s, [], b, false⟩ : Transcript U) else none
    ⟨⟨out, [], 0, 0⟩, 3⟩
  | .ask r next =>
    let offer := respond D k x s r
    let a := offer.value
    let action := route i t sent (a.op - 1) r a.reply
    let tail := resume (fun done y ↦ drive k x i t answer done a.state (next y))
      (action.resume sent answer)
    record r a offer.steps action tail

theorem drive_value (k : Nat) (x : Ω) (i : Nat) (t : Nat → Bits n)
    (answer : Bits n → Bits n) (sent : Bool) (s : State U S) (a : Strategy U (Reply n R))
    (j : Nat) (save : Transcript U → T) :
    (drive D k x i t answer sent s a).value.output.map save =
      finish i t sent answer (D.script k x s j save a) := by
  induction a generalizing sent s j save with
  | stop => cases sent <;> rfl
  | ask r next ih =>
    simp only [drive, respond_value, Controller.script, route_reading, record]
    generalize (route i t sent _ r _).resume sent answer = response
    cases response with
    | none => rfl
    | some p =>
      rw [Option.map_map]
      exact ih _ _ _ _ _

theorem drive_balance (k : Nat) (x : Ω) (i : Nat) (t : Nat → Bits n)
    (answer : Bits n → Bits n) (sent : Bool) (s : State U S) (a : Strategy U (Reply n R)) :
    let z := (drive D k x i t answer sent s a).value
    z.calls + sent.toNat = z.output.isSome.toNat := by
  induction a generalizing sent s with
  | stop => cases sent <;> rfl
  | ask r next ih =>
    let ans := D.plain k x s r
    have h := route_balance i t sent (ans.op - 1) r ans.reply answer
    simp only [drive, record, respond_value, Option.isSome_map] at h ⊢
    generalize (route i t sent (ans.op - 1) r ans.reply).resume sent answer = p at h ⊢
    cases p with
    | none =>
      simp only [resume, abort, Nat.add_zero]
      exact h
    | some p =>
      have tail := ih p.2 p.1 ans.state
      simp only [Option.map_some, Option.getD_some] at h
      rw [Nat.add_right_comm, h, Nat.add_comm]
      exact tail

theorem drive_one (k : Nat) (x : Ω) (i : Nat) (t : Nat → Bits n)
    (answer : Bits n → Bits n) (sent : Bool) (s : State U S) (a : Strategy U (Reply n R)) :
    (drive D k x i t answer sent s a).value.calls ≤ 1 := by
  have h := drive_balance D k x i t answer sent s a
  dsimp only at h
  exact (Nat.le_add_right _ _).trans (h.trans_le (by cases Option.isSome _ <;> decide))

theorem drive_response_blind (k : Nat) (x : Ω) (i : Nat) (t : Nat → Bits n)
    (a b : Bits n → Bits n) (s : State U S) (p : Strategy U (Reply n R)) :
    (drive D k x i t a false s p).value.calls = (drive D k x i t b false s p).value.calls := by
  have h (z : Bits n → Bits n) := drive_value D k x i t z false s p 0 id
  have balance (z : Bits n → Bits n) := drive_balance D k x i t z false s p
  simp only [Option.map_id_fun, id_eq, finish, Bool.false_eq_true, ite_false] at h
  simp only [Bool.toNat_false, Nat.add_zero, h, Option.isSome_map] at balance
  exact (balance a).trans (balance b).symm

variable {D} {rank : S → Nat}

def turnBound (q : Nat) := heightBound q + 40

structure Valid (D : Controller U Ω S R P n) (s : State U S) (q l : Nat)
    (z : Tick (Audit U)) : Prop where
  fresh : ∀ e ∈ z.value.consumed, D.available s e ∧ e < q
  distinct : z.value.consumed.Nodup
  requests : z.value.requests ≤ l
  complete : ∀ tr, z.value.output = some tr →
    tr.log.length = z.value.requests ∧ ViewBound tr.log q
  work : z.steps ≤ l * turnBound q + 3

theorem abort_valid (D : Controller U Ω S R P n) (s : State U S) (q l : Nat) :
    Valid D s q l abort :=
  ⟨by simp [abort], List.nodup_nil, Nat.zero_le _, by simp [abort],
    by simp only [abort]; omega⟩

theorem record_valid {s : State U S} {a : Answer (State U S) (Reply n R)} {r : Request U}
    {d : Route n R} {z : Tick (Audit U)} {price : Nat}
    (tail : Valid D a.state q l z)
    (older : ∀ e, D.available a.state e → D.available s e)
    (used : ∀ e, d.touch = some e → D.available s e ∧ ¬ D.available a.state e ∧ e < q)
    (head : ∀ u v, Query.compromise u v = r.record a → v.card ≤ q)
    (cost : price ≤ heightBound q + 21) :
    Valid D s q (l + 1) (record r a price d z) := by
  constructor
  · intro e he
    simp only [record, List.mem_append, Option.mem_toList] at he
    rcases he with he | he
    · have h := used _ he
      exact ⟨h.1, h.2.2⟩
    · have h := tail.fresh _ he
      exact ⟨older _ h.1, h.2⟩
  · simp only [record]
    cases h : d.touch with
    | none => exact tail.distinct
    | some e =>
      exact List.nodup_cons.mpr ⟨fun he ↦ (used _ h).2.1 (tail.fresh _ he).1, tail.distinct⟩
  · exact Nat.succ_le_succ tail.requests
  · intro tr ok
    simp only [record, Option.map_eq_some_iff] at ok
    obtain ⟨last, done, rfl⟩ := ok
    obtain ⟨len, views⟩ := tail.complete _ done
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro u v h
    rcases List.mem_cons.mp h with h | h
    · exact head u v h
    · exact views u v h
  · have call : d.calls ≤ 1 := by cases d <;> simp [Route.calls]
    have le := tail.work
    simp only [record, Nat.succ_mul, turnBound] at le ⊢
    omega

theorem drive_valid (num : D.Numbered rank) (views : Shows D k)
    (x : Ω) (i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n)
    (sent : Bool) (s : State U S) {a : Strategy U (Reply n R)} (bound : a.Within l)
    (remaining : rank s.1 + l ≤ q + 1) :
    Valid D s q l (drive D k x i t answer sent s a) := by
  induction a generalizing sent s l with
  | stop b =>
    refine ⟨by simp [drive], List.nodup_nil, Nat.zero_le _, ?_, by simp only [drive]; omega⟩
    intro tr ok
    cases sent <;> simp [drive] at ok
    subst tr
    exact ⟨rfl, by simp [ViewBound]⟩
  | ask r next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have size : (D.sample s.1).seen.card ≤ q := seen_card num (by omega)
      obtain ⟨grow, older⟩ := num.next k x s r
      simp only [drive, respond_value]
      apply record_valid _ older _ _ (respond_steps D size k x r)
      · generalize (route i t sent _ r _).resume sent answer = p
        cases p with
        | none => exact abort_valid _ _ _ _
        | some p => exact ih p.2 p.1 _ (bound p.2) (by omega)
      · intro e he
        have h := route_consumed num k x s r i t sent he
        exact ⟨h.1, h.2.1, by omega⟩
      · intro u v he
        cases r <;> simp [Request.record] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (Finset.card_le_card (views _ _ _)).trans size

variable (D) (A : Game.Player U (Reply n R))

def simulate (k i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n) (x : Ω) :
    Tick (Audit U) :=
  let start := D.init k x
  let z := drive D k x i t answer false (start.1, ∅) (A (.inl start.2))
  ⟨z.value, z.steps + 4⟩

theorem simulate_output (k i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n) (x : Ω) :
    (simulate D A k i t answer x).value.output =
      ((D.tree A k x).probe i t).map (fun p ↦ p.2 (answer p.1)) := by
  let a := D.init k x
  simpa only [Option.map_id_fun, id_eq, finish, Bool.false_eq_true, ite_false] using!
    drive_value D k x i t answer false (a.1, ∅) (A (.inl a.2)) 0 id

theorem simulate_calls (k i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n) (x : Ω) :
    (simulate D A k i t answer x).value.calls = ((D.tree A k x).probe i t).isSome.toNat := by
  have h := drive_balance D k x i t answer false ((D.init k x).1, ∅)
    (A (.inl (D.init k x).2))
  have eq := congrArg (fun o ↦ o.isSome.toNat) (simulate_output D A k i t answer x)
  simp only [Bool.toNat_false, Nat.add_zero] at h
  simp only [Option.isSome_map] at eq
  exact h.trans eq

theorem simulate_one (k i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n) (x : Ω) :
    (simulate D A k i t answer x).value.calls ≤ 1 :=
  drive_one D _ _ _ _ _ false _ _

variable {D A}

def simulationBound (q : Nat) := q * turnBound q + 7

theorem simulate_valid (num : D.Numbered rank) (views : Shows D k) (hA : Game.QueryBound A q)
    (i : Nat) (t : Nat → Bits n) (answer : Bits n → Bits n) (x : Ω) :
    let z := simulate D A k i t answer x
    z.value.requests ≤ q ∧ z.value.consumed.Nodup ∧
      (∀ e ∈ z.value.consumed, e < q) ∧
      (∀ tr, z.value.output = some tr → tr.log.length ≤ q ∧ ViewBound tr.log q) ∧
      z.steps ≤ simulationBound q := by
  have valid := drive_valid num views x i t answer false ((D.init k x).1, ∅)
    (hA (.inl (D.init k x).2)) (q := q) (Nat.add_comm _ _ ▸
      (Nat.add_le_add_left (num.initial k x) q))
  refine ⟨valid.requests, valid.distinct, fun e he ↦ (valid.fresh _ he).2, ?_,
    Nat.add_le_add_right valid.work 4⟩
  intro tr ok
  exact ⟨(valid.complete _ ok).1.trans_le valid.requests, (valid.complete _ ok).2⟩

theorem simulation_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ simulationBound (q z)) :=
  (hq.mul ((height_poly hq).add (PolyBound.const 40))).add (PolyBound.const 7)

end Proofs.BeeKEM.Security.Cost.Selected
