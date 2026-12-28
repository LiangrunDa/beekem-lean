module

public import Proofs.BeeKEM.Security.CommonCostPrefixStock
public import Proofs.BeeKEM.Security.CommonCostPrefixReply

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick)
open Cost.Exposed (size plain_size)
open Adaptive.Meter (Reader)

variable {P : Suite} {m q h n : Nat} {X : Type} {w : Inputs P m q h}
    (R : Reader w) (mark : User m → Bool) (hh : 0 < h) (fill : P.SK) (g : MapKey P n)
    (k : Nat) (s : Public.State (User m) P) (r : Request (User m))

def width (q : Nat) : Tick Nat :=
  match r, s.1 with
  | .update u, some b =>
    let key := info u (b.tree u)
    ⟨if key.value.1.isSome then (Repeated.slot q b.rank).val+1 else 0,key.steps+7⟩
  | .compromise _, some b => ⟨min (q+1) (b.rank-1),6⟩
  | .reveal u c, _ =>
    ⟨(Public.read s u c).elim 0 (fun p ↦ (Repeated.slot q p.op).val+1),7⟩
  | _, _ => ⟨0,3⟩

theorem width_value (q : Nat) : (width s r q).value = required q s r := by
  cases r <;> cases eq : s.1 <;> simp only [width,required,eq,info_value] <;> rfl

theorem width_steps (room : size s.1 ≤ q+1) : (width s r q).steps ≤ keyCost q+7 := by
  cases r <;> cases eq : s.1 <;> simp only [width,eq] <;> try omega
  rw [eq] at room
  exact Nat.add_le_add_right (key_steps _ _ room) _

def request : Tick (Option (Stock.Answer P n m) × List (Field m q)) :=
  let d := width s r q
  let a := load R mark d.value
  let y := send a.value.1 hh fill g k s r
  ⟨(y.value,a.value.2),d.steps+a.steps+y.steps+4⟩

theorem request_value :
    (request R mark hh fill g k s r).value =
      let a := (Prefix.collect mark (required q s r)).eval w
      (if a.1.permits hh fill k s r then some (a.1.send hh fill g k s r) else none,a.2) := by
  simp only [request,width_value,load_value,send_value]

theorem request_size {y : Stock.Answer P n m}
    (ok : (request R mark hh fill g k s r).value.1 = some y) :
    size y.1.1 ≤ size s.1+1 := by
  rw [request_value] at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact plain_size _ k s r
  · contradiction

theorem request_length : (request R mark hh fill g k s r).value.2.length ≤ countReads m q :=
  load_length _ _ _

def askCost (m q h : Nat) := keyCost q+7+price m q h+sendCost q h (count m q h)+4

theorem request_steps (cheap : R.Within) (room : size s.1 ≤ q+1) :
    (request R mark hh fill g k s r).steps ≤ askCost m q h :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (width_steps s r room)
    (load_steps R mark _ cheap)) (send_steps _ hh fill g k s r room)) 4

theorem ask_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ askCost (m z) (q z) (h z)) :=
  ((((key_poly pq).add (PolyBound.const 7)).add (price_poly pm pq ph)).add
    (send_poly pq ph (sizes_poly pm pq ph))).add (PolyBound.const 4)

theorem simulate_ask (next : Response P n m → Guide P n m X) :
    (simulate mark hh fill g k s (.ask r next)).eval w =
      let z := (request R mark hh fill g k s r).value
      match z.1 with
      | none => (none,z.2)
      | some y =>
        let t := (simulate mark hh fill g k y.1 (next y.2)).eval w
        (t.1,z.2 ++ t.2) := by
  rw [simulate,Decision.eval_chain,request_value]
  simp only [Decision.value]
  split <;> rename_i h <;> simp [h,Decision.eval]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
