module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsRegion

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (level want Good)
open RowBox (roof)
open Cover (touched)
open TracePlan (required)
open Names (mandatory)
open LeafChoice (blocked)

variable {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}
    {k L B R : Nat} {E : Evidence m q h} {M N : Profile m q}
    {T : Finset (Slot q)} {f : Slot q → Nat} {v : Stack q h} {d : Fin h}
    {A : Finset (User m)}

variable {u : Space m q h}

def proofAt (E : Evidence m q h) (i : Slot q) (T : Finset (Slot q)) (u : Space m q h) :=
  ∃ M f, Good E i M ∧ inside M (roof E M) T f ∧ u ∈ region E T M f

theorem owns (good : Good E i (encode i (seed u))) (t : Transcript (User m)) :
    proofAt E i (rows i t) u := by
  let M := encode i (seed u)
  have fit : inside M (roof E M) (rows i t) (highest u.2) := by
    intro j mem
    have eq : highest u.2 j = M.keep j := (Density.encode_own i t (seed u)).2 j mem
    rw [eq]
    exact ⟨le_rfl,(RowBox.lower_le good).2 j⟩
  refine ⟨M,_,good,fit,mem_product.mpr ⟨range_iff.mpr ?_,own_draw fit⟩⟩
  exact ⟨fun _ ↦ id,good.1.1⟩

theorem proof_iff (run : Replay.RealLog q hh k t) :
    proofAt (Evidence.byLog q h k t) i (rows i t) u ↔
    (Evidence.byLog q h k t).Valid (encode i (seed u)) := by
  constructor
  · rintro ⟨M,f,good,valid,mem⟩
    exact (Density.serves_zero run).mp (serves good valid mem)
  exact fun ok ↦ owns ⟨ok,Replay.Mixed.deep ..,Replay.Mixed.cap i (seed u)⟩ t

def fits (h k B : Nat) (i : Slot q) (t : Transcript (User m)) :=
  let E := Evidence.byLog q h k t
  let T := rows i t
  ∃ M f, Good E i M ∧ inside M (roof E M) T f ∧ cost E T M f ≤ B

def rate (h B : Nat) := 6^(h+1) * B^2

theorem dense (ok : fits h k B i t) :
    Density.Dense (seed (m := m) (q := q) (h := h)) (rate h B) k 0 i t := by
  obtain ⟨M,f,good,valid,le⟩ := ok
  refine (region_lower good valid).trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
  apply card_le_card
  intro u mem
  exact Density.mem_accepted.mpr (Density.accept_iff.mpr (serves good valid mem))

theorem checked (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (ok : fits h k B i t) : TracePlan.CheckedOld hh k i t := by
  obtain ⟨_,_,good,_⟩ := ok
  exact (run.checked hit).mp good.full

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LayerCuts
