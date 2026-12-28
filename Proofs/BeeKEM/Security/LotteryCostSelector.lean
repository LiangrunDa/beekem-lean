module

public import Proofs.BeeKEM.Security.LotteryCostPins
public import Proofs.BeeKEM.Security.LotteryCostMain
public import Proofs.BeeKEM.Security.LotteryEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory

variable {m q d p : Nat → Nat}

def width (m q d : Nat → Nat) (z : Nat) := m z+1+(q z+1)+d z

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (pd : PolyBound d) :
    PolyBound (width m q d) :=
  let one := PolyBound.const 1
  ((pm.add one).add (pq.add one)).add pd

theorem poly_log (pd : Cover.Logarithmic d) : PolyBound d :=
  Cost.poly_of_le (Cover.log_iff.mp pd) (fun _ ↦ Nat.lt_two_pow_self.le)

theorem pool_short (pm : PolyBound m) (pq : PolyBound q) (pd : PolyBound d) :
    Short (pool m q d) :=
  short_pow (width_poly pm pq pd)

theorem draw_law (m q d : Nat → Nat) (z : Nat) {h : Nat} (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (AddressSampler.sample x).value)
      (AddressSampler.choices (budget q z) (width m q d z) h)
      (Averaging.draw (budget q z * pool m q d z * budget q z) h) :=
  AddressSampler.sample_law (Nat.succ_pos _) hh

abbrev Selectors (m q : Nat → Nat) := ∀ z, Nat → Spots (m z) (q z)

def selection (s : Selectors m q) (d : Nat → Nat) :
    Strategies m q (pool m q d) (fun z ↦ copies (m z) (q z)) :=
  fun z k ↦ draw (d z) k (clear (q z) k) (s z k) (reference (m z) (q z))

variable {s : Selectors m q}

def machines (V : ∀ z k, Scanner (s z k)) (d : Nat → Nat) : Engine (selection s d) :=
  fun z k ↦ (V z k).program (d z) k

def charge (m q d p : Nat → Nat) (z : Nat) := Scanner.bound (m z) (q z) (d z) (p z)

theorem machines_bound (V : ∀ z k, Scanner (s z k)) (d : Nat → Nat)
    (cost : ∀ z k, 1 ≤ k → (V z k).Within (p z)) :
    Engine.Bounded (machines V d) (charge m q d p) :=
  fun z k hk ↦ (V z k).bounded (d z) k (cost z k hk)

theorem charge_poly (pm : PolyBound m) (pq : PolyBound q) (pd : PolyBound d) (pp : PolyBound p) :
    PolyBound (charge m q d p) :=
  Scanner.bound_poly pm pq pd pp

def program (m q d : Nat → Nat) : Engine (choices m q d) :=
  machines (s := fun z _ ↦ places (m z) (q z)) (fun z _ ↦ plainScanner (m z) (q z)) d

def price (m q d : Nat → Nat) := charge m q d (fun z ↦ plainBound (q z))

theorem program_bound (m q d : Nat → Nat) : Engine.Bounded (program m q d) (price m q d) :=
  fun z k _ ↦ (plainScanner (m z) (q z)).bounded (d z) k plain_steps

theorem program_poly (pm : PolyBound m) (pq : PolyBound q) (pd : PolyBound d) :
    PolyBound (price m q d) :=
  charge_poly pm pq pd (plain_poly pq)

def pinPrice (m q d : Nat → Nat) := charge m q d (fun z ↦ pinsBound (m z) (q z))

theorem pin_poly (pm : PolyBound m) (pq : PolyBound q) (pd : PolyBound d) :
    PolyBound (pinPrice m q d) :=
  charge_poly pm pq pd (pins_poly pm pq)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
