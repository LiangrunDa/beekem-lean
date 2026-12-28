module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmReach

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
namespace Driver

open Cost (Tick)

variable {u j : Nat}

variable (C : Program P m)

def charge (q u : Nat) := q + u + prepare q + Machine.total q q (q+1) + 30

theorem charge_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ charge (q z) (u z)) :=
  let next := pq.add (PolyBound.const 2)
  (((pq.add pu).add ((next.mul next).mul (PolyBound.const 16))).add
    (Machine.total_poly pq pq (pq.add (PolyBound.const 1)))).add (PolyBound.const 30)

theorem limits {z : Outcome a} (fit : z.stage.budget ≤ q) (n : Nat) :
    Machine.Limit (routine C n z) (q+1) (Machine.total q q (q+1)) := by
  let total := Machine.total z.last.others.length z.last.late (q+1)
  have enough : total ≤ Machine.total q q (q+1) := z.stage.price fit
  constructor
  · exact (Nat.le_add_right _ _).trans (z.cost.trans (Nat.succ_le_succ fit))
  · intro hs len
    have cap := Machine.build_bound z.last.late
      (Machine.readBit a z.last.second z.last.others z.early watch hs)
      (a :: z.last.second :: z.last.others)
      (fun u ↦ Machine.readBit_steps a z.last.second z.last.others z.early watch hs u len)
    refine cap.trans (le_trans ?_ enough)
    simp only [total, Machine.total, Machine.price, List.length_cons]
    rw [show z.last.others.length+1+1 = z.last.others.length+2 from rfl]
    omega
  · intro hs len
    have cap := Nat.add_le_add_right (Machine.readBit_steps a z.last.second z.last.others
      z.early watch hs a len) 1
    refine cap.trans (le_trans ?_ enough)
    simp only [total, Machine.total, Machine.price]
    omega

theorem enter {z : Outcome a} (fit : z.stage.budget ≤ q) (early : Bool)
    (pending : List (Request (User m))) (ys : History P m n) (len : ys.length ≤ q+2) :
    (Machine.enter (routine C n z) early pending ys).steps ≤ Machine.total q q (q+1) + 4 := by
  have bound := (limits C fit n).extend ys len
  unfold Machine.enter
  split <;> dsimp only <;> omega

theorem dispatch_steps (c : Code P a) (fit : c.erase.Fits q j)
    (ys : History P m n) (len : ys.length ≤ q+2) :
    (dispatch C j ys c).steps ≤ prepare q + Machine.total q q (q+1) + 10 := by
  cases c with
  | again => change 5 ≤ _; omega
  | finish stop =>
    let z : Outcome a := ⟨j,stop⟩
    have valid : z.stage.budget ≤ q := fit
    have cost := enter C valid true (z.rest j) ys len
    have pre : prepare z.stage.budget ≤ prepare q := by unfold prepare; gcongr
    change prepare z.stage.budget +
      (Machine.enter (routine C n z) true (z.rest j) ys).steps + 6 ≤ _
    omega

theorem move_steps {s : State P m n} (valid : Good q u s.1)
    (len : s.2.seen.length ≤ q+2) :
    (move C s).steps ≤ charge q u := by
  rcases s with ⟨mode,state⟩
  cases mode with
  | send who z =>
    have cap := (limits C (z := z) valid n).test state.seen len
    simp only [move, Machine.code, charge]
    split <;> dsimp only <;> omega
  | _ => simp only [move, charge]; omega

theorem resume_steps {s : State P m n} (valid : Good q u s.1)
    (len : s.2.seen.length ≤ q+1) (y : Response (User m) P (n+1)) :
    (resume C s y).steps ≤ charge q u := by
  rcases s with ⟨mode,state⟩
  change state.seen.length ≤ _ at len
  have le : (state.seen ++ [y]).length ≤ q+2 := by simp only [List.length_append]; simpa
  cases mode with
  | send who z =>
    have cost := enter C (z := z) valid state.early state.pending.tail _ le
    simp only [resume, Machine.code, charge]
    omega
  | snapshot who p next =>
    have read := valid (inspect y)
    have cost := dispatch_steps C _ read.2.2 _ le
    simp only [resume, charge]
    have := read.1
    omega
  | _ => simp only [resume, charge]; omega

theorem within (ok : C.Valid q u) (n : Nat) :
    (actor C n).Within (q+1) (charge q u) := by
  constructor
  · intro y
    simp only [actor, begin, charge]
    split <;> dsimp only <;> omega
  · intro d s seen le
    have info := reached C ok seen
    exact move_steps C info.1 (info.2.trans_le (Nat.succ_le_succ le))
  · intro d s req seen lt _ y
    have info := reached C ok seen
    exact resume_steps C info.1 (info.2.trans_le lt) y

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
