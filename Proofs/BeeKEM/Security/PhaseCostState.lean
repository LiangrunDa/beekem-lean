module

public import Proofs.BeeKEM.Security.PhaseCostRecord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Meter

open Cost (Tick ViewBound)
open Cost.Exposed (size)

structure State (U : Type) [DecidableEq U] (P : Suite) (σ : Type) where
  body : σ
  cache : Cache U P
  log : List (Query U)
  calls : Nat

variable {U σ : Type} [DecidableEq U] {P : Suite} {n d q : Nat}

def pack (v : σ) (g : Seen U P) (qs : List (Query U)) (j : Nat) : State U P σ :=
  ⟨v,store g,qs,j⟩

def step (s : State U P σ) (r : Request U) (a : Answer U P n) (v : σ) :
    Tick (State U P σ) :=
  let g := save s.cache r a
  let e := note s.cache.data r a
  ⟨⟨v,g.value,e.value :: s.log,s.calls+r.cost⟩,g.steps+e.steps+6⟩

theorem step_value (v w : σ) (g : Seen U P) (qs : List (Query U)) (j : Nat)
    (r : Request U) (a : Answer U P n) :
    (step (pack v g qs j) r a w).value =
      pack w (Phase.advance g r a) (Phase.record g r a :: qs) (j+r.cost) := by
  simp only [step,pack,save_value]
  rw [show (store g).data = g.map row from rfl,note_value]

def finish (s : State U P σ) (k : Nat) (b : Bool) : Tick Bool :=
  let t := Cost.check s.cache.graph k s.log.reverse
  ⟨b && t.value,s.log.length*2+t.steps+4⟩

theorem finish_value (v : σ) (g : Seen U P) (qs : List (Query U)) (j k : Nat)
    (b : Bool) :
    (finish (pack v g qs j) k b).value =
      (b && (Cost.check (Public.graph (g,∅)) k qs.reverse).value) := by
  simp only [finish,pack,store_graph]

structure Sized (s : State U P σ) (d : Nat) : Prop where
  group : ∃ g : Seen U P, store g = s.cache ∧ size g ≤ d
  length : s.log.length = d
  views : ViewBound s.log d
  calls : s.calls ≤ d

theorem start (v : σ) : Sized (pack (U := U) (P := P) v none [] 0) 0 :=
  ⟨⟨none,rfl,le_rfl⟩,rfl,fun _ _ h ↦ (List.not_mem_nil h).elim,le_rfl⟩

variable {s : State U P σ}

theorem Sized.step (h : Sized s d) (r : Request U) (a : Answer U P n) (v : σ) :
    Sized (Meter.step s r a v).value (d+1) := by
  obtain ⟨⟨g,eq,room⟩,len,views,calls⟩ := h
  have same : s = pack s.body g s.log s.calls := by simp only [pack, eq]
  rw [same,step_value]
  refine ⟨⟨_,rfl,(advance_size g r a).trans (Nat.succ_le_succ room)⟩,
    congrArg Nat.succ len,record_view r a room views,?_⟩
  exact Nat.add_le_add calls (by cases r <;> simp [Request.cost])

def stepCost (q : Nat) := (q*2+22)+(q*2+13)+6

theorem step_steps (h : Sized s d) (hd : d ≤ q) (r : Request U)
    (a : Answer U P n) (v : σ) : (step s r a v).steps ≤ stepCost q := by
  obtain ⟨g,eq,room⟩ := h.group
  have le := Nat.mul_le_mul_right 2 (room.trans hd)
  simp only [step,← eq]
  exact Nat.add_le_add_right (Nat.add_le_add
    ((next_steps g r a).trans (Nat.add_le_add_right le 22))
    ((note_steps g r a).trans (Nat.add_le_add_right le 13))) 6

def finishCost (q : Nat) := q*2+Cost.checkBound q q+4

theorem finish_steps (h : Sized s d) (hd : d ≤ q) (k : Nat) (b : Bool) :
    (finish s k b).steps ≤ finishCost q := by
  have len := h.length.le.trans hd
  refine Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right 2 len)
    (Cost.check_steps (by simpa only [List.length_reverse] using len) ?_)) 4
  intro u v hit
  exact (h.views _ _ (List.mem_reverse.mp hit)).trans hd

theorem step_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ stepCost (q z)) :=
  let two := pq.mul (PolyBound.const 2)
  ((two.add (PolyBound.const 22)).add (two.add (PolyBound.const 13))).add (PolyBound.const 6)

theorem finish_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ finishCost (q z)) :=
  ((pq.mul (PolyBound.const 2)).add (Cost.check_poly pq pq)).add (PolyBound.const 4)

end Proofs.BeeKEM.Security.Live.Phase.Meter
