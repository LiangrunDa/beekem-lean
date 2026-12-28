module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMinorityLower
public import Proofs.BeeKEM.Security.SelectLevelsFoldRelativeAll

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

structure Region (d : Target.Selectors m q) (s : Pinned.Schedule q) (W : Law m)
    (z r : Nat) (p : Transcript (User (m z)) → Prop) : Prop where
  sub : ∀ t, p t → event d z (s.win z) t
  pos : (W z (s.win z)).value (event d z (s.win z)) ≠ 0
  large : (W z (s.win z)).value (event d z (s.win z)) ≤
    (r:ℝ≥0∞) * (W z (s.win z)).value p

theorem whole (pos : (W z (s.win z)).value (event d z (s.win z)) ≠ 0) :
    Region d s W z 1 (event d z (s.win z)) :=
  ⟨fun _ ↦ id,pos,by rw [Nat.cast_one,one_mul]⟩

theorem Spread.lower (ok : Spread a b d s W) (area : Region d s W z r p)
    {I : Type} [Fintype I] [DecidableEq I]
    (A B : Transcript (User (m z)) → Finset I) (clear : ∀ t, p t → Disjoint (A t) (B t))
    (works : ∀ T, ∃ c : Pool m q b z,
      ∀ t, fits p A B T t → serves d z (s.win z) c.val t) :
    z^(b+b) ≤ r * 2^((mixed (W z (s.win z)) p A B).card+1) := by
  refine Opposing.lower _ p A B clear ?_ area.pos
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top ((W z _).bound _)) area.large
  intro T
  obtain ⟨c,hit⟩ := works T
  rw [Nat.cast_pow]
  exact (mul_le_mul_right ((W z _).mono fun t h ↦ ⟨area.sub t h.1,hit t h⟩) _).trans
    ((ok z).2 c)

variable {n u : Nat}

noncomputable def conflicts (d : Target.Selectors m q) (s : Pinned.Schedule q) (W : Law m)
    (z : Nat) (p : Transcript (User (m z)) → Prop) (D : Encoder (m z) (q z) n) :=
  mixed (W z (s.win z)) p
    (D.invert (Varying.positive q z) (s.win z) (d z).2.2.1)
    (D.keep (Varying.positive q z) (s.win z) (d z).2.2.1)

theorem Spread.encoding (ok : Spread a b d s W) (area : Region d s W z r p)
    (D : Encoder (m z) (q z) n) (cheap : D.Within u)
    (fee : Encoder.fee (m z) (q z) n u ≤ budget q b z)
    (valid : ∀ t, p t → D.consistent (Varying.positive q z) (s.win z) (d z).2.2.1 t) :
    z^(b+b) ≤ r * 2^((conflicts d s W z p D).card+1) := by
  refine ok.lower area _ _ valid fun T ↦ ?_
  let i := (d z).2.2.1
  let c : Entry (m z) (q z) := ⟨D.policy i T,D.reader i T⟩
  refine ⟨⟨c,fun t l v ↦ (D.steps i T cheap t l v).trans fee⟩,fun t yes ↦ ?_⟩
  obtain ⟨_,_,run,_,hit⟩ := area.sub t yes.1
  exact (D.covered_iff _ _ _ T t run hit).mpr yes.2

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
