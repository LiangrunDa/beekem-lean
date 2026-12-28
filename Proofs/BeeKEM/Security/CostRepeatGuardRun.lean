module

public import Proofs.BeeKEM.Security.CostRepeatGuardStep
public import Proofs.BeeKEM.Security.GuardReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Guard

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {q n l : Nat} {i : Slot q}

namespace Cache

variable (c : Cache P q) (u : Bool) (r : Earlier i) (side : Draw P q) (k : Nat)
    (t : Nat → Bits n) (dummy z : Bits n) (other : Exposed.Other Bool P n i.val)

def run (sent : Bool) (s : Public.State Bool P) :
    Strategy Bool (Pair.Response P n) → Tick (Option (Transcript Bool))
  | .stop b => ⟨if sent then some ⟨Public.graph s, [], b, false⟩ else none, 3⟩
  | .ask req next =>
    let ok := c.gate u r side k s.1 req
    if ok.value then
      let a := c.plain u side k i s req
      match Public.move i.val t dummy z (Public.offTarget i.val dummy other) sent req a.value with
      | none => ⟨none, ok.steps + a.steps + 12⟩
      | some b =>
        let tail := run b.1 a.value.state (next b.2)
        ⟨tail.value.map (fun tr ↦ tr.record req a.value),
          ok.steps + a.steps + tail.steps + 20⟩
    else ⟨none, ok.steps + 1⟩

theorem run_value (sent : Bool) (s : Public.State Bool P) (a : Strategy Bool (Pair.Response P n)) :
    (c.run u r side k t dummy z other sent s a).value =
      (c.inputs u i side).guardRun k i.val t dummy z (Public.offTarget i.val dummy other)
        (fun p ↦ (c.approve u r p).value) (Repeated.Guard.give side) sent s a := by
  induction a generalizing sent s with
  | stop => rfl
  | ask req next ih =>
    simp only [run, gate_value, plain_value, Public.Inputs.guardRun]
    split
    · cases Public.move i.val t dummy z (Public.offTarget i.val dummy other) sent req
        ((c.inputs u i side).plain k s req) with
      | none => rfl
      | some b => simp only [Option.bind_some, ih]
    · rfl

def turnBound (q : Nat) := gateBound q + plainBound q + 20

theorem run_steps (sent : Bool) (s : Public.State Bool P)
    {a : Strategy Bool (Pair.Response P n)} (h : a.Within l)
    (room : Exposed.size s.1 + l ≤ q+1) :
    (c.run u r side k t dummy z other sent s a).steps ≤ l * turnBound q + 3 := by
  induction a generalizing sent s l with
  | stop => exact Nat.add_le_add_right (Nat.zero_le _) 3
  | ask req next ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      have seen : Exposed.size s.1 ≤ q+1 := by omega
      have gate := c.gate_steps u r side k seen req
      have act := c.plain_steps (i := i) u side k s seen req
      have grow := Exposed.plain_size (c.inputs u i side) k s req
      rw [← c.plain_value] at grow
      rw [run, Nat.succ_mul]
      dsimp only
      split
      · split
        · exact (Nat.add_le_add_right (Nat.add_le_add gate act) 12).trans
            (by unfold turnBound; omega)
        · rename_i b _
          have tail := ih b.2 b.1 (c.plain u side k i s req).value.state (h b.2) (by omega)
          exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add gate act) tail) 20).trans
            (by unfold turnBound; omega)
      · exact (Nat.add_le_add_right gate 1).trans (by unfold turnBound; omega)

theorem run_log (sent : Bool) (s : Public.State Bool P)
    {a : Strategy Bool (Pair.Response P n)} (h : a.Within l)
    (room : Exposed.size s.1 + l ≤ q+1) {tr : Transcript Bool}
    (ok : (c.run u r side k t dummy z other sent s a).value = some tr) :
    tr.log.length ≤ l ∧ ViewBound tr.log (q+1) := by
  rw [run_value, ← walk_value] at ok
  exact walk_log _ _ _ _ _ _ _ _ _ _ _ h room ok

end Cache

variable (e : P.SK ↪ Bits n) (u : Bool) (r : Earlier i) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat)
    (x : Side P n i) (vs : Fin 2 → Version P) (z : Bits n)

def observe : Tick Bool :=
  let c := cache u r x.1 vs
  let a := A (.inl (.ready (c.value.inputs u i x.1).initial))
  let call := c.value.run u r x.1 k (Position.extend x.2 (e fill)) (e fill) z (other e i x.1)
    false (none, ∅) a
  let test := Selected.post k call.value
  ⟨test.value, c.steps + call.steps + test.steps + 9⟩

theorem judge_value (k : Nat) (v : Option (Transcript Bool)) :
    (Selected.post k v).value = Repeated.Guard.judge k v := by
  rw [Bool.eq_iff_iff, Repeated.Guard.judge_iff]
  cases v with
  | none => simp [Selected.post]
  | some tr => simp [Selected.post_iff]

theorem observe_value :
    (observe e u r fill A k x vs z).value =
      Repeated.Guard.judge k ((Repeated.Guard.machine u r x.1 vs).guarded k i.val
        (Position.extend x.2 (e fill)) (e fill) z (other e i x.1)
        (Repeated.Guard.pick u r x.1 vs) (Repeated.Guard.give x.1) A) := by
  simp only [observe, Cache.run_value, Cache.inputs_eq, Cache.approve_value, Public.Inputs.guarded]
  exact judge_value _ _

def viewer : Path.Viewer (Repeated.Guard.replay e u r fill A k).delivery where
  run x _ _ vs z := observe e u r fill A k x vs z
  correct x _ _ vs z := observe_value e u r fill A k x vs z

def viewBound (q : Nat) :=
  2 * (q+1) + 12 + ((q+1) * Cache.turnBound q + 3) + (checkBound (q+1) (q+1) + 2) + 9

theorem viewer_bound (queries : Game.QueryBound A (q+1)) :
    Path.Bounded (viewer e u r fill A k) (viewBound q) := by
  intro x pk root vs z
  let c := (cache u r x.1 vs).value
  have init := queries (.inl (.ready (c.inputs u i x.1).initial))
  have work := c.run_steps u r x.1 k (Position.extend x.2 (e fill)) (e fill) z (other e i x.1)
    false (none, ∅) init (Nat.zero_add _).le
  have log (tr : Transcript Bool) :=
    c.run_log u r x.1 k (Position.extend x.2 (e fill)) (e fill) z (other e i x.1)
      false (none, ∅) init (Nat.zero_add _).le (tr := tr)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (cache_steps u r x.1 vs) work) (Selected.post_steps log)) 9

theorem view_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ viewBound (q z)) :=
  let m := hq.add (PolyBound.const 1)
  let prep := ((PolyBound.const 2).mul m).add (PolyBound.const 12)
  let step := ((Cache.gate_poly hq).add (Cache.plain_poly hq)).add (PolyBound.const 20)
  ((prep.add ((m.mul step).add (PolyBound.const 3))).add
    ((check_poly m m).add (PolyBound.const 2))).add (PolyBound.const 9)

end Proofs.BeeKEM.Security.Cost.Repeat.Guard
