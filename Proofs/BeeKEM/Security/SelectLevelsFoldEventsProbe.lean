module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

def extend (m : Nat) (i : Slot q) : Slot (Reserve.big m q) :=
  Fin.castLE (Nat.succ_le_succ (Reserve.le_big m q)) i

def Works (B : Storage.Table m q) (h k : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Storage.Matches B k i t ∧ Safe h (rows B i) (extend m i) t

def probe (B : Storage.Table m q) (h k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick Bool :=
  let a := Storage.probe B k i t
  let b := check h (rows B i) (extend m i) t
  ⟨a.value && b.value,a.steps+b.steps+2⟩

theorem probe_iff (B : Storage.Table m q) (h k : Nat) (i : Slot q) (t : Transcript (User m)) :
    (probe B h k i t).value = true ↔ Works B h k i t := by
  simp only [probe,Bool.and_eq_true,Storage.probe_iff,check_iff,Works]

def probeFee (m q h : Nat) := Storage.probeFee m q (q+1) + fee m (Reserve.big m q) h + 2

theorem probe_steps (B : Storage.Table m q) (h k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (probe B h k i t).steps ≤ probeFee m q h :=
  let cap := Nat.succ_le_succ (Reserve.le_big m q)
  Nat.add_le_add_right (Nat.add_le_add (Storage.probe_steps B k i len views)
    (check_steps h _ _ (len.trans cap) fun x s mem ↦ (views x s mem).trans cap)) _

theorem probe_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ probeFee (m z) (q z) (h z)) :=
  ((Storage.probe_poly pm pq (pq.add (PolyBound.const 1))).add
    (fee_poly pm (Reserve.big_poly pm pq) ph)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
