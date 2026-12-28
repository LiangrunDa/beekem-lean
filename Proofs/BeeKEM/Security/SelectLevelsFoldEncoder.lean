module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLabels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

structure Encoder (m q N : Nat) where
  initial : User m → Signal N
  run : Transcript (User m) → Tick (Slot q → Signal N)
  past : ∀ j : Slot q, ∀ t r, Joint (j.val+1) t r → (run t).value j = (run r).value j

namespace Encoder

variable (D : Encoder m q N) (hh : 0 < h) (k : Nat) (i : Slot q)
    (T : Finset (User N)) (t : Transcript (User m))

def label : Coord m q → Signal N := Sum.elim D.initial (D.run t).value

def initials := univ.filter fun x ↦ Signal.apply (D.initial x) T = true

def rows := univ.filter fun j ↦ Signal.apply ((D.run t).value j) T = true

def policy : Policy m q where
  initial x := decide (x ∈ D.initials T)
  rows t j := decide (j = i ∨ j < i ∧ j ∈ D.rows T t)
  past j t r eq := by
    simp only [rows,mem_filter,D.past j t r eq]

theorem selected : (D.policy i T).atLog t = Cuts.mask i (D.initials T) (D.rows T t) := rfl

def Within (p : Nat) :=
  ∀ t, t.log.length ≤ q+1 → ViewBound t.log (q+1) → (D.run t).steps ≤ p

def reader : Reader (D.policy i T) where
  run t :=
    let y := D.run t
    let bits := Cost.Path.table fun j : Slot q ↦
      (⟨decide (j = i ∨ j < i ∧ Signal.apply (y.value j) T = true),N+12⟩ : Tick Bool)
    ⟨bits.value,y.steps + bits.steps + (m+1)*(N+12) + 7⟩
  correct t := by
    funext j
    simp only [Cost.Path.table_value,policy,rows,mem_filter,mem_univ,true_and]

def fee (m q N p : Nat) := p + ((q+1)*(N+12+3)+2) + (m+1)*(N+12) + 7

theorem steps {p : Nat} (small : D.Within p) :
    (D.reader i T).Within (fee m q N p) := by
  intro t len views
  apply Nat.add_le_add_right _ 7
  apply Nat.add_le_add_right _ ((m+1)*(N+12))
  exact Nat.add_le_add (small _ len views) (Cost.Path.table_steps (p := N+12) fun _ ↦ le_rfl)

theorem fee_poly {m q N p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound N) (pp : PolyBound p) :
    PolyBound (fun z ↦ fee (m z) (q z) (N z) (p z)) :=
  let cell := pn.add (PolyBound.const 12)
  let run := ((pq.add (PolyBound.const 1)).mul (cell.add (PolyBound.const 3))).add
    (PolyBound.const 2)
  ((pp.add run).add ((pm.add (PolyBound.const 1)).mul cell)).add (PolyBound.const 7)

end Encoder

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
