module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityPositions
public import Proofs.BeeKEM.Security.SelectLevelsFoldOrdinalSecurity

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

variable {u : Nat} {C : Policy (m z) (q z)}

theorem Spread.predict (ok : Spread a b d s W) (area : Region d s W z r p)
    (R : Reader C) (cheap : R.Within u)
    (fee : Encoder.fee (m z) (q z) (m z+1+q z) (Policy.sepFee (m z) (q z) u) ≤ budget q b z) :
    z^(b+b) ≤ r * 2^((conflicts d s W z p (Policy.separate R)).card+1) := by
  refine ok.encoding area _ (Policy.separate_steps R cheap) fee ?_
  intro t mem
  obtain ⟨_,_,run,_,hit⟩ := area.sub t mem
  exact (Policy.sep_consistent R run hit).mpr (area.full mem)

open Adaptive.Ordinal (alphabet named)

def ordinalFee (m q : Nat) := Encoder.fee m q (alphabet m q) (Adaptive.Ordinal.fee m q)

theorem ordinal_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ ordinalFee (m z) (q z)) :=
  Encoder.fee_poly pm pq ((pm.add (PolyBound.const 1)).mul (pq.add (PolyBound.const 2)))
    (Adaptive.Ordinal.fee_poly pm pq)

theorem Spread.ordinal (ok : Spread a b d s W) (area : Region d s W z r p)
    (fee : ordinalFee (m z) (q z) ≤ budget q b z) :
    z^(b+b) ≤ r * 2^((conflicts d s W z p (named (m z) (q z))).card+1) := by
  refine ok.encoding area _ (Adaptive.Ordinal.within _) fee ?_
  intro t mem
  obtain ⟨_,_,run,_,hit⟩ := area.sub t mem
  exact (Adaptive.Ordinal.consistent_iff run hit).mpr (area.full mem)

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
