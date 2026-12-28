module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesBallot
public import Proofs.BeeKEM.Security.LiveGrowingFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles.Meter

open Growing Live.Wave Wide Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Cost (Tick)
open IdealSecret

variable {m n q d u : Nat} {P : Suite}

namespace Binary

open MeasureTheory SingleChallenge
open Growing.All (People second guests covers)

def actors (P : Suite) (n m r d : Nat) : Program P (n+1) (m+1) :=
  program P n (Growing.All.distinct m) r d

def extend (w : Fin d → People m) (j : Nat) : People m :=
  if h : j < d then w ⟨j,h⟩ else 0

theorem code (w : Fin d → People m) : pattern d (extend w) = List.ofFn w := by
  rw [pattern,List.ofFn_inj]
  exact funext fun j ↦ dite_eq_left j.isLt

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Data (People m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

local notation "A" => Program.player (actors P n m r d)
local notation "L" => (law μ (uniform (n+1)))

def support : Set (List (People m)) :=
  {log | 0 < (L).real {ω |
      let T := (D.derived f).game.run A k (fun _ ↦ false) ω
      names T = log ∧ Game.Accept k true T}}

theorem positive (width : m+2 ≤ 2^(n+1)) (room : 0 < k ∧ k ≤ r)
    (w : Fin d → People m) : List.ofFn w ∈ support μ D f k r d := by
  rw [←code w]
  exact reaches (Growing.All.distinct m) r d μ D f k width room _ (fun _ _ ↦ covers _)

theorem support_eq (width : m+2 ≤ 2^(n+1)) (room : 0 < k ∧ k ≤ r) :
    support μ D f k r d = Set.range (List.ofFn : (Fin d → People m) → List (People m)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro log hit
    let E := {ω | let T := (D.derived f).game.run A k (fun _ ↦ false) ω
      names T = log ∧ Game.Accept k true T}
    have hE : E.Nonempty := by
      by_contra! h
      have hp : 0 < (L).real E := hit
      simp [h] at hp
    obtain ⟨⟨z,ys⟩,seen,_⟩ := hE
    unfold actors at seen
    rw [value] at seen
    obtain ⟨path,_⟩ := ideal_path k ys r d (picker 0 (second m) (guests m) (n+1))
      (fun key ↦ key 0) (Growing.All.distinct m) D f z
    rw [←seen,path.names_eq]
    exact ⟨_,rfl⟩
  rintro _ ⟨w,rfl⟩
  exact positive μ D f k r d width room w

theorem support_card (width : m+2 ≤ 2^(n+1)) (room : 0 < k ∧ k ≤ r) :
    (support μ D f k r d).ncard = (m+2)^d := by
  rw [support_eq μ D f k r d width room,Set.ncard_range_of_injective List.ofFn_injective]
  simp [Nat.card_eq_fintype_card,People,User]

theorem original_card (width : m+2 ≤ 2^(n+1)) (room : 0 < k ∧ k ≤ r) :
    {log | 0 < (L).real {ω |
      let T := D.controller.source.game.run A k (fun _ ↦ false) ω
      names T = log ∧ Game.Accept k true T}}.ncard = (m+2)^d := by
  rw [←D.original]
  exact support_card μ D Data.unchanged k r d width room

theorem full_chance (width : m+2 = 2^(n+1)) (room : 0 < k ∧ k ≤ r)
    (w : Fin d → People m) :
    (L).real {ω |
      let T := (D.derived f).game.run A k (fun _ ↦ false) ω
      names T = List.ofFn w ∧ Game.Accept k true T} = (1 / 2^(n+1))^d * (1/2) := by
  rw [←code w,actors,chance (Growing.All.distinct m) r d μ D f k room]
  have onto : Function.Bijective (label (m := m+1) (n+1)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨distinct width.le, by rw [IdealSecret.card]; simpa [User] using width⟩
  have cell (x : People m) :
      {v | (picker 0 (second m) (guests m) (n+1) v).val = x} = {label (n+1) x} := by
    ext v
    obtain ⟨y,rfl⟩ := onto.2 v
    rw [Set.mem_ofPred,Set.mem_singleton_iff,pick_of_mem width.le (covers y),onto.1.eq_iff]
  simp only [mass,cell,uniform_real_singleton,Finset.prod_const,Finset.card_range]

end Binary

end LocalCycles.Meter
end Proofs.BeeKEM.Security.Live.Phase
