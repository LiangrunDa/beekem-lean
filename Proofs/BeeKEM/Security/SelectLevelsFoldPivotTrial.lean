module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotSeed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

abbrev Choice (m N : Nat) := (Fin N × Fin N) × (Fin (m+2) × Fin (m+2))

def width (m N : Nat) := Fintype.card (Choice m N)

theorem width_eq : width m N = N*N*((m+2)*(m+2)) := by
  simp only [width,Choice,Fintype.card_prod,Fintype.card_fin]

noncomputable def trial (D : Fin N → Table m q) (y : Seed m q) (a : Fin (width m N)) :
    Table m q :=
  let r := (Fintype.equivFin (Choice m N)).symm a
  applySeed (D r.1.1) (D r.1.2) y r.2.1 r.2.2

theorem trial_works {D : Fin N → Table m q} {a b : Fin N} {y : Seed m q}
    (joint : Disjoint (bad (D a) s H k i t) (bad (D b) s H k i t))
    (yes : y ∈ favorable (D a) (D b) s H k i t) :
    ∃ j, defects (trial D y j) k i t ⊆ s := by
  obtain ⟨u,v,good⟩ := applies joint yes
  refine ⟨Fintype.equivFin (Choice m N) ((a,b),(u,v)),?_⟩
  simpa only [trial,Equiv.symm_apply_apply] using good

theorem frequent {D : Fin N → Table m q} {a b : Fin N}
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (joint : Disjoint (bad (D a) s H k i t) (bad (D b) s H k i t))
    (few : s.card ≤ R) (cheap : cost (D a) (D b) s H k i t ≤ w) :
    Sampling.dense (trial D) (Sampling.order k i t) w R := by
  unfold Sampling.dense
  rw [← count log hit joint]
  refine Nat.mul_le_mul cheap (card_le_card ?_)
  intro y mem
  obtain ⟨j,sub⟩ := trial_works joint mem
  exact Sampling.mem_success.mpr ⟨j,by rw [Sampling.errors_eq]; exact (card_le_card sub).trans few⟩

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
