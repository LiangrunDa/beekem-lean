module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

structure Same (s t : Transcript U) : Prop where
  dag : s.dag = t.dag
  rot : ∀ x e, Query.update x e ∈ s.log ↔ Query.update x e ∈ t.log
  ask : ∀ x j i, Query.challenge x j i ∈ s.log ↔ Query.challenge x j i ∈ t.log
  guess : s.guess = t.guess

variable {s t : Transcript U} {p : Instant.Rule U} {V R : Type} {a b : Answer V R} {r : Request U}

theorem Same.record (h : Same s t) : Same (s.record r a) (t.record r a) where
  dag := h.dag
  rot _ _ := by simp only [Transcript.record,List.mem_cons,h.rot]
  ask _ _ _ := by simp only [Transcript.record,List.mem_cons,h.ask]
  guess := h.guess

theorem Same.drop (h : Same s t) (x : U) (a : Answer V R) : Same s (t.record (.compromise x) a) where
  dag := h.dag
  rot _ _ := by simp [Transcript.record,Request.record,h.rot]
  ask _ _ _ := by simp [Transcript.record,Request.record,h.ask]
  guess := h.guess

theorem Same.idle (h : Same s t) (x : U) (a : Answer V R) : Same (s.record (clean (.compromise x)) a) t where
  dag := h.dag
  rot _ _ := by simp [Transcript.record,Request.record,clean,Veil.send,Veil.quiet,h.rot]
  ask _ _ _ := by simp [Transcript.record,Request.record,clean,Veil.send,Veil.quiet,h.ask]
  guess := h.guess

variable [DecidableEq U]

theorem Same.tip (h : Same s t) (i : Nat) (x : U) :
    Reserve.tip s.dag s.log i x = Reserve.tip t.dag t.log i x := by
  rw [Reserve.tip_eq,Reserve.tip_eq,h.dag]
  congr 1
  ext
  simp only [mem_rotations,h.rot]

theorem Same.accept (h : Same s t) : Instant.Accept p s ↔ Instant.Accept p t := by
  simp only [Instant.Accept,PrivateTips,h.tip,h.ask,h.guess]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
