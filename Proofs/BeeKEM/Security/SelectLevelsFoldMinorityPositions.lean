module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityGame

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

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

open Finset Opposing
open Adaptive (need avoid)
open Neighborhood (Coord)

variable {a b z r : Nat} {d : Target.Selectors m q} {s : Pinned.Schedule q} {W : Law m}
    {p : Transcript (User (m z)) → Prop}

def preset {u v : Nat} (M : Mask u v) : Entry u v :=
  ⟨⟨M.initial,fun _ ↦ M.row,fun _ _ _ _ ↦ rfl⟩,⟨fun _ ↦ ⟨M.row,v+1⟩,fun _ ↦ rfl⟩⟩

def fixed (q : Nat → Nat) (b z : Nat) (M : Mask (m z) (q z)) : Pool m q b z :=
  ⟨preset M,fun _ _ _ ↦ Nat.le_add_right _ _⟩

noncomputable def positions (d : Target.Selectors m q) (s : Pinned.Schedule q) (W : Law m)
    (z : Nat) (p : Transcript (User (m z)) → Prop) : Finset (Coord (m z) (q z)) :=
  mixed (W z (s.win z)) p (need (Varying.positive q z) (d z).2.2.1)
    (avoid (s.win z) (d z).2.2.1)

theorem Region.full (area : Region d s W z r p) {t} (mem : p t) :
    Cuts.Full (Varying.positive q z) (s.win z) (d z).2.2.1 t := by
  obtain ⟨pos,_,run,clear,hit⟩ := area.sub t mem
  exact (Slice.clear_iff pos run hit).mp clear

theorem Spread.positions_bound (ok : Spread a b d s W) (area : Region d s W z r p) :
    z^(b+b) ≤ r * 2^((positions d s W z p).card+1) := by
  let i := (d z).2.2.1
  refine ok.lower area (need (Varying.positive q z) i) (avoid (s.win z) i) ?_ ?_
  · intro t mem
    obtain ⟨_,_,run,_,hit⟩ := area.sub t mem
    exact (Adaptive.full_iff run hit).mp (area.full mem)
  intro T
  refine ⟨fixed q b z (Cuts.mask i T.toLeft T.toRight),fun t yes ↦ ?_⟩
  obtain ⟨_,_,run,_,hit⟩ := area.sub t yes.1
  change Covers (Cuts.mask i T.toLeft T.toRight) _ _ _ _
  rw [Covers,Cuts.free_iff,Cuts.contains_iff run hit.2.2]
  refine ⟨⟨disjoint_left.mpr ?_,Cuts.target_permitted run hit,disjoint_left.mpr ?_⟩,?_,?_⟩
  · exact fun x inT no ↦ disjoint_left.mp yes.2.2 (mem_toLeft.mp inT) (inl_mem_disjSum.mpr no)
  · exact fun x inT no ↦ disjoint_left.mp yes.2.2 (mem_toRight.mp inT) (inr_mem_disjSum.mpr no)
  · exact fun _ hx ↦ mem_toLeft.mpr (yes.2.1 (inl_mem_disjSum.mpr hx))
  exact fun _ hx ↦ mem_toRight.mpr (yes.2.1 (inr_mem_disjSum.mpr hx))

theorem opposing_position {c} (mem : c ∈ positions d s W z p) :
    (∃ t, p t ∧ c ∈ need (Varying.positive q z) (d z).2.2.1 t) ∧
    (∃ t, p t ∧ c ∈ avoid (s.win z) (d z).2.2.1 t) :=
  members _ _ _ _ mem

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
