module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}

def lookup (B : Rules m q) (z k : Nat) : Option (Fin (B.size z)) → Entry (m z) (q z)
  | none => blank _ _
  | some j => ⟨B.entry z k j,B.read z k j⟩

def extract (B : Rules m q) (pq : PolyBound q)
    (j : ∀ z, Nat → Option (Fin (B.size z))) : Solo m q where
  atWindow z k := lookup B z k (j z k)
  fee := by
    obtain ⟨f,poly,fee⟩ := B.fee
    refine ⟨_,(pq.add (PolyBound.const 1)).add poly,?_⟩
    intro z k pos t len views
    cases j z k with
    | none => exact Nat.le_add_right _ _
    | some i => exact (fee z k pos i t len views).trans (Nat.le_add_left _ _)

def covered (d : Target.Selectors m q) (p : PublicEvent m) (B : Rules m q) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ B.covers d z k t

theorem dominant (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (pq : PolyBound q) (B : Rules m q) :
    ∃ c : Solo m q, ∀ z k, mass q W (covered d p B) z k ≤
      (B.size z : ℝ≥0∞) * mass q W (accepts d p c) z k := by
  choose j best using fun z k ↦ (W z k).best (p z k) (fun i ↦ serves d z k (lookup B z k i))
  let c := extract B pq j
  refine ⟨c,fun z k ↦ ?_⟩
  let a := clipped q z k
  let s := fun i : Fin (B.size z) ↦ serves d z a (lookup B z a (some i))
  have bound := (W z a).directory_le s (covered d p B z a) (fun i ↦ i)
    (e := mass q W (accepts d p c) z k) (fun i ↦
      ((W z a).mono (fun _ h ↦ ⟨h.1.1,h.2⟩)).trans (best z a (some i)))
  have no : miss (covered d p B z a) s (fun i ↦ i) = (fun _ ↦ False) := by
    funext t
    apply propext
    refine iff_false_intro fun lost ↦ ?_
    obtain ⟨i,hit⟩ := lost.1.2
    exact lost.2 i hit
  rw [no,(W z a).empty,zero_add] at bound
  exact bound

theorem Diffuse.covered (ok : Diffuse W d p) (pq : PolyBound q) (B : Rules m q) :
    UniformSmall (mass q W (covered d p B)) := by
  obtain ⟨c,hi⟩ := dominant W d p pq B
  exact ((ok.2 c).mul_poly B.poly).mono fun z k _ ↦ hi z k

theorem Directories.detectable (all : Directories W d) (pq : PolyBound q) :
    Detectable W d := by
  intro p sub none
  apply UniformSmall.by_approximation
  intro a
  obtain ⟨B,few⟩ := all a
  have thin : Diffuse W d p := ⟨sub,none⟩
  refine ⟨_,_,few,thin.covered pq B,fun z k _ ↦ ?_⟩
  let j := clipped q z k
  rw [mass,(W z j).split (p z j) (B.covers d z j),add_comm]
  exact add_le_add ((W z j).mono fun t h ↦ ⟨sub z j t h.1,h.2⟩) le_rfl

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
