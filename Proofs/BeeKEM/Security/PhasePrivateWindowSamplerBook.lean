module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSampler

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

def bitsFor (s N : Nat → Nat) := fun z ↦ s z * N z

def size (N L : Nat → Nat) := fun z ↦ N z * L z

def code (s N : Nat → Nat) (z : Nat) :
    Fin (count (bitsFor s N) z) ≃ Fin ((count s z)^(N z)) :=
  finCongr (pow_mul 2 (s z) (N z))

def ticket (r s N : Nat → Nat) (z j : Nat) :
    Fin (count r z) × Fin ((count s z)^(N z)) :=
  let u := Extra.unpack r (bitsFor s N) z j
  (u.1,code s N z u.2)

theorem ticket_join (z : Nat) (i : Fin (count r z)) (v : Fin (count (bitsFor s N) z)) :
    ticket r s N z (Extra.join r (bitsFor s N) z (i,v)).val = (i,code s N z v) := by
  simp only [ticket, Extra.unpack_join]

variable (G : Sampler m q r s L W)

def Fast : Prop :=
  ∃ p u, PolyBound p ∧ PolyBound u ∧ ∀ z j a, 1 ≤ a →
    (G.read z j a).steps ≤ p z ∧ (G.read z j a).value.Within (p z) ∧
    ∀ v, (G.program z j a v).steps ≤ u z ∧ (G.program z j a v).value.Within (u z)

variable (N : Nat → Nat) (pos : ∀ z, 0 < N z)

def book : Book m q (size N L) W where
  positive z := Nat.mul_pos (pos z) (G.positive z)
  field j z a := G.field z (ticket r s N z j).1 a
  rows j z a := assemble (G.rows z (ticket r s N z j).1 a) (ticket r s N z j).2
  routine j z a :=
    ⟨compiled _ (G.program z (ticket r s N z j).1 a) (ticket r s N z j).2,
      r z + s z * N z + 12⟩
  read j z a :=
    let g := G.read z (ticket r s N z j).1 a
    ⟨g.value,g.steps + (r z + s z * N z + 12)⟩

theorem book_fast (pr : PolyBound r) (ps : PolyBound s) (pN : PolyBound N)
    (fast : G.Fast) : (G.book N pos).Fast := by
  obtain ⟨p,u,pp,pu,ok⟩ := fast
  have extra := (pr.add (ps.mul pN)).add (PolyBound.const 12)
  refine ⟨_,_,pp.add extra,((pu.add pu).add (PolyBound.const 16)).add extra,?_⟩
  intro j z a ha
  obtain ⟨price,read,test⟩ := ok z (ticket r s N z j).1 a ha
  have h := compiled_fast _ _ (ticket r s N z j).2 test
  refine ⟨Nat.le_add_left _ _,Nat.add_le_add_right price _,⟨?_,?_⟩,?_⟩
  · intro i x
    exact (h.initial i x).trans (Nat.le_add_right _ _)
  · intro i l xs len views
    exact (h.read i l xs len views).trans (Nat.le_add_right _ _)
  intro l xs len views
  exact (read l xs len views).trans (Nat.le_add_right _ _)

def Hit (z : Nat) (j : Fin (count r z)) (a : Nat) (x : Transcript (User (m z)))
    (v : Fin (count s z)) : Prop :=
  Book.registered (G.field z j a) a (G.rows z j a v) x

theorem pass_iff (z : Nat) (j : Fin (count r z)) (a : Nat) (x : Transcript (User (m z)))
    (v : Fin (count (bitsFor s N) z)) :
    (G.book N pos).Pass (Extra.join r (bitsFor s N) z (j,v)).val z a x ↔
    ∃ i, G.Hit z j a x (finFunctionFinEquiv.symm (code s N z v) i) := by
  simp only [Book.Pass, book, ticket_join, Hit]
  exact assemble_iff _ _ _ _ _

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
