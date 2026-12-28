module

public import Proofs.BeeKEM.Security.PhasePrivateWindowExtraValue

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

structure Sampler (m q r s L W : Nat → Nat) where
  positive : ∀ z, 0 < L z
  field : ∀ z, Fin (count r z) → Nat → Feature (m z) (q z) (W z)
  rows : ∀ z, Fin (count r z) → Nat → Fin (count s z) → Online (m z) (q z) (L z)
  read : ∀ z j a, Tick (Feature.Program (field z j a))
  program : ∀ z j a v, Tick (Routine (rows z j a v))

namespace Sampler

section Fixed

variable {m q w N L W : Nat} (D : Fin w → Online m q L)

def pick (v : Fin (w^N)) (i : Fin (N*L)) : Fin w :=
  finFunctionFinEquiv.symm v (finProdFinEquiv.symm i).1

def assemble (v : Fin (w^N)) : Online m q (N*L) where
  initial i := (D (pick v i)).initial (finProdFinEquiv.symm i).2
  read i := (D (pick v i)).read (finProdFinEquiv.symm i).2

variable (C : ∀ v, Tick (Routine (D v))) (v : Fin (w^N))

def compiled : Routine (assemble D v) where
  initial i x :=
    let g := C (pick v i)
    let result := g.value.initial (finProdFinEquiv.symm i).2 x
    ⟨result.value,g.steps + result.steps + 16⟩
  read i l xs :=
    let g := C (pick v i)
    let result := g.value.read (finProdFinEquiv.symm i).2 l xs
    ⟨result.value,g.steps + result.steps + 16⟩
  initial_value i x := (C (pick v i)).value.initial_value _ x
  read_value i l xs := (C (pick v i)).value.read_value _ l xs

theorem compiled_fast {u : Nat} (cheap : ∀ i, (C i).steps ≤ u ∧ (C i).value.Within u) :
    (compiled D C v).Within (u+u+16) := by
  constructor
  · intro i x
    have h := cheap (pick v i)
    exact Nat.add_le_add_right (Nat.add_le_add h.1 (h.2.initial _ x)) _
  intro i l xs len views
  have h := cheap (pick v i)
  exact Nat.add_le_add_right (Nat.add_le_add h.1 (h.2.read _ l xs len views)) _

theorem assemble_iff (F : Feature m q W) (a : Nat) (t : Transcript (User m)) :
    Book.registered F a (assemble D v) t ↔
      ∃ i, Book.registered F a (D (finFunctionFinEquiv.symm v i)) t := by
  constructor
  · rintro ⟨i,ok⟩
    exact ⟨(finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2,ok⟩
  rintro ⟨i,j,ok⟩
  refine ⟨finProdFinEquiv (i,j),?_⟩
  change ValidMask _ a t (Traffic.Guard.guarded
    (D (finFunctionFinEquiv.symm v (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)) F
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 t)
  simpa only [Equiv.symm_apply_apply] using ok

end Fixed

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
