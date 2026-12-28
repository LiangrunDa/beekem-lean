module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealReach
public import Proofs.BeeKEM.Security.LiveBroadcastWarmDriverCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

namespace Driver

open Common.Route (Initial)
open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {u r l : Nat}

variable (C : Program P n m)

def charge (q u : Nat) := q + u + Warm.Driver.prepare q + Machine.total q q (q+1) + 40

theorem charge_poly {q u : Nat → Nat} (pq : PolyBound q) (pu : PolyBound u) :
    PolyBound (fun z ↦ charge (q z) (u z)) :=
  let next := pq.add (PolyBound.const 2)
  (((pq.add pu).add ((next.mul next).mul (PolyBound.const 16))).add
    (Machine.total_poly pq pq (pq.add (PolyBound.const 1)))).add (PolyBound.const 40)

def script (z : Outcome a) : Warm.Program P m :=
  ⟨a, fun _ _ ↦ ⟨.finish z.last,0⟩, C.step.vote⟩

theorem limits {z : Outcome a} (fit : z.stage.budget ≤ q) :
    Machine.Limit (routine C z) (q+1) (Machine.total q q (q+1)) :=
  Warm.Driver.limits (script C z) fit n

theorem enter {z : Outcome a} (fit : z.stage.budget ≤ q) (early : Bool)
    (pending : List (Request (User m))) (ys : Replies P m n) (len : ys.length ≤ q+2) :
    (Machine.enter (routine C z) early pending ys).steps ≤ Machine.total q q (q+1) + 4 :=
  Warm.Driver.enter (script C z) fit early pending ys len

theorem move_steps {s : State P m n} (valid : Good C q s.1)
    (len : s.2.seen.length ≤ q+2) :
    (move C s).steps ≤ charge q u := by
  rcases s with ⟨mode,state⟩
  cases mode with
  | send who z =>
    have cap := (limits C (z := z) valid).test state.seen len
    simp only [move, Machine.code, charge]
    split <;> dsimp only <;> omega
  | _ => simp only [move, charge]; omega

variable (ok : C.step.Fits q u)
include ok

theorem dispatch_steps (pk : Initial P m) (r d : Nat) (ls : Inbox P n) (ys : Replies P m n)
    (len : ls.length = d+1) (bound : d+r = C.step.limit) (count : ys.length ≤ q+2) :
    (dispatch C pk r d ls ys).steps ≤ u + Warm.Driver.prepare q + Machine.total q q (q+1) + 18 := by
  let z := C.step.erase.endAt pk d ls
  have short : d ≤ C.step.limit := by omega
  have valid : z.stage.budget ≤ q :=
    (Nat.le_add_right _ _).trans (ok.queries pk ls d len short)
  have cost := enter C valid true (z.rest d) ys count
  have pre : Warm.Driver.prepare z.stage.budget ≤ Warm.Driver.prepare q := by unfold Warm.Driver.prepare; gcongr
  have cut := C.step.erase.before pk ok.queries d ls len short
  have fee := ok.cost pk ls (by omega)
  have last : (finish C pk d ls ys).steps ≤ (C.step.close pk ls).steps +
      Warm.Driver.prepare q + Machine.total q q (q+1) + 12 := by
    change (C.step.close pk ls).steps + Warm.Driver.prepare z.stage.budget +
      (Machine.enter (routine C z) true (z.rest d) ys).steps + 8 ≤ _
    omega
  cases r with
  | zero => rw [dispatch]; omega
  | succ r =>
    simp only [dispatch]
    split <;> dsimp only <;> omega

theorem resume_steps {s : State P m n} (valid : Good C q s.1)
    (len : s.2.seen.length ≤ q+1) (y : Reply P m n) :
    (resume C s y).steps ≤ charge q u := by
  rcases s with ⟨mode,state⟩
  change state.seen.length ≤ _ at len
  have le : (state.seen ++ [y]).length ≤ q+2 := by simp only [List.length_append]; simpa
  cases mode with
  | send who z =>
    have cost := enter C (z := z) valid state.early state.pending.tail _ le
    simp only [resume, Machine.code, charge]
    omega
  | reveal pk r d ls pairs =>
    have cost := dispatch_steps C ok pk r d ((pairs,inspect y)::ls) state.seen
      (congrArg Nat.succ valid.1) valid.2 (by omega)
    simp only [resume, charge]
    omega
  | _ => simp only [resume, charge]; omega

theorem within : (actor C).Within (q+1) (charge q u) := by
  constructor
  · intro y
    simp only [actor, begin, charge]
    split <;> dsimp only <;> omega
  · intro d s seen le
    have info := reached C ok.queries seen
    exact move_steps C info.1 (info.2.trans (Nat.succ_le_succ le))
  · intro d s req seen lt _ y
    have info := reached C ok.queries seen
    exact resume_steps C ok info.1 (info.2.trans lt) y

end Driver
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
