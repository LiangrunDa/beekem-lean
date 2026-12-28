module

public import Proofs.BeeKEM.Security.PhaseCostSchedule
public import Proofs.BeeKEM.Security.PhaseTicket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open IdealSecret
open Wide.Select.Meter.Log (fillBound fill_poly)
open Wide.Select.Lottery (Short short_pow)

variable {n N Q b : Nat} {J : Partition Q N}

def word (n Q : Nat) (s : Fin (2^(n*Q))) (i : Fin Q) : Tick (Bits n) :=
  Cost.Path.table fun j ↦
    ⟨Wide.Select.Lottery.Retry.bits (n*Q) s (finProdFinEquiv (j,i)),10⟩

theorem word_value (s : Fin (2^(n*Q))) (i : Fin Q) (j : Fin n) :
    (word n Q s i).value j =
      finTwoEquiv ⟨s.val / 2^(i.val+Q*j.val) % 2,Nat.mod_lt _ (by decide)⟩ := by
  rw [word,table_value]
  rfl

theorem word_steps (s : Fin (2^(n*Q))) (i : Fin Q) :
    (word n Q s i).steps ≤ fillBound n 10 :=
  table_steps (fun _ ↦ le_rfl)

def readTicket (n N Q : Nat) (d : Fin (N * 2^(n*Q))) : Tick (Fin N × (Fin Q → Bits n)) :=
  let s : Fin N × Fin (2^(n*Q)) := finProdFinEquiv.symm d
  let a := Cost.Path.table (word n Q s.2)
  ⟨(s.1,a.value),a.steps+8⟩

theorem ticket_value (d : Fin (N * 2^(n*Q))) :
    (readTicket n N Q d).value = ticket n N Q d := by
  refine Prod.ext (ticket_first _ _ _ _).symm ?_
  funext i j
  simp only [readTicket,table_value,word,ticket_bit]

def readCost (n Q : Nat) := fillBound Q (fillBound n 10)+8

theorem ticket_steps (d : Fin (N * 2^(n*Q))) :
    (readTicket n N Q d).steps ≤ readCost n Q :=
  Nat.add_le_add_right (table_steps fun i ↦ word_steps _ i) 8

def sampleCost (n N Q : Nat) := 8 * Nat.clog 2 (N * 2^(n*Q)) + 16

def prepare (R : Schedule J) (n : Nat) (d : Fin (N * 2^(n*Q))) :
    Tick (Segment Q × (Fin Q → Bits n)) :=
  let a := readTicket n N Q d
  let j := R.load a.value.1
  ⟨(j.value,a.value.2),a.steps+j.steps+5⟩

theorem prepare_value (R : Schedule J) (d : Fin (N * 2^(n*Q))) :
    (prepare R n d).value = (segment J (ticket n N Q d).1,(ticket n N Q d).2) := by
  simp only [prepare,ticket_value,R.correct]

def setupCost (n N Q b : Nat) := readCost n Q+b+5+sampleCost n N Q

theorem prepare_steps (R : Schedule J) (fee : R.Within b) (d : Fin (N * 2^(n*Q))) :
    (prepare R n d).steps+sampleCost n N Q ≤ setupCost n N Q b :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (ticket_steps _)
    (fee (readTicket n N Q d).value.1)) 5) _

section Poly

variable {n N Q b : Nat → Nat}

theorem seed_short (pn : PolyBound n) (pN : Short N) (pQ : PolyBound Q) :
    Short (fun z ↦ N z * 2^(n z*Q z)) :=
  pN.mul (short_pow (pn.mul pQ))

theorem read_poly (pn : PolyBound n) (pQ : PolyBound Q) :
    PolyBound (fun z ↦ readCost (n z) (Q z)) :=
  (fill_poly pQ (fill_poly pn (PolyBound.const 10))).add (PolyBound.const 8)

theorem sample_poly (pn : PolyBound n) (pN : Short N) (pQ : PolyBound Q) :
    PolyBound (fun z ↦ sampleCost (n z) (N z) (Q z)) :=
  ((PolyBound.const 8).mul (seed_short pn pN pQ)).add (PolyBound.const 16)

theorem setup_poly (pn : PolyBound n) (pN : Short N) (pQ : PolyBound Q) (pb : PolyBound b) :
    PolyBound (fun z ↦ setupCost (n z) (N z) (Q z) (b z)) :=
  (((read_poly pn pQ).add pb).add (PolyBound.const 5)).add (sample_poly pn pN pQ)

end Poly

end Proofs.BeeKEM.Security.Live.Phase.Meter
