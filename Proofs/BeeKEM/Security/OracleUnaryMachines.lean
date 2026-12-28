module

public import Proofs.BeeKEM.Security.OracleUnaryMachine
public import Proofs.BeeKEM.Security.OracleRoundTripLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace Unary

open Atomic (Key Cipher Output)
open Single.Meter (Once serve)

variable {P : Suite} {n : Nat}

def key (P : Suite) : Machine (Key P) (RoundTrip.TrialInput P) where
  price := Atomic.keyCost
  fee := 12
  reply b a x :=
    let u := a (OneKey.Meter.challenge b x)
    ⟨u.value,u.steps+6⟩
  idle _ := ⟨false,1⟩
  invert a y := (a y).map Bool.not
  false_bit _ _ := rfl
  neg_bit _ _ _ := rfl
  mono h r y := (h y).trans r
  idle_cost _ := by exact (by decide : 1 ≤ 12)
  inv_cost h y := Nat.add_le_add (h y) (by decide)
  sim_cost h b x := Nat.add_le_add (h _) (by decide)

def output (e : P.SK ↪ Bits n) : Machine (Output P n) (Batch.Pair P × Bits n) where
  price := Atomic.outputCost
  fee := n+12
  reply b a x :=
    let u := a x.1.1 (if b then e x.1.2 else x.2)
    ⟨u.value,u.steps+(n+4)⟩
  idle _ _ := ⟨false,1⟩
  invert a y v := (a y v).map Bool.not
  false_bit _ _ := rfl
  neg_bit _ _ _ := rfl
  mono h r y v := (h y v).trans r
  idle_cost _ _ := by change 1 ≤ n+12; omega
  inv_cost h y v := Nat.add_le_add (h y v) (by omega)
  sim_cost h b x := Nat.add_le_add (h _ _) (by omega)

def reverse (t : Cipher P) : Cipher P :=
  match t.value with
  | .stop b => ⟨.stop (!b),t.steps+2⟩
  | .ask l r f => ⟨.ask l r (fun c ↦ (f c).map Bool.not),t.steps+2⟩

theorem reverse_reply (t : Cipher P) (send : P.SK → P.SK → P.CT) :
    (serve (reverse t) send).value = !(serve t send).value ∧
    (serve (reverse t) send).steps ≤ (serve t send).steps+3 := by
  cases t with
  | mk u steps =>
    cases u <;> simp [serve,reverse,Tick.map]
    omega

theorem reverse_price {t : Cipher P} {len : P.SK → Nat} {r : Nat}
    (p : Atomic.cipherCost len t r) : Atomic.cipherCost len (reverse t) (r+12) := by
  constructor
  · intro send
    exact (reverse_reply t send).2.trans (Nat.add_le_add (p.1 send) (by decide))
  · intro l r f same
    unfold reverse at same
    cases eq : t.value with
    | stop b => simp [eq] at same
    | ask x y g =>
      simp only [eq,Once.ask.injEq] at same
      rw [← same.1,← same.2.1]
      exact p.2 _ _ _ eq

def cipher (len : P.SK → Nat) : Machine (Cipher P) (P.DK × P.Coins) where
  price := Atomic.cipherCost len
  fee := 12
  reply b a x :=
    let u := serve a (Single.Meter.challenge b x.1 x.2)
    ⟨u.value,u.steps+6⟩
  idle := ⟨.stop false,1⟩
  invert := reverse
  false_bit _ _ := rfl
  neg_bit _ a _ := (reverse_reply a _).1
  mono h r := ⟨fun send ↦ (h.1 send).trans r,h.2⟩
  idle_cost := ⟨fun _ ↦ (by decide : 2 ≤ 12),fun _ _ _ h ↦ nomatch h⟩
  inv_cost h := reverse_price h
  sim_cost h b x := Nat.add_le_add (h.1 _) (by decide)

end Unary

end Proofs.BeeKEM.Security.Oracle.RandomBits
