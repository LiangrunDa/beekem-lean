module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSliceTriple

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

open Varying (height poly_height)
open Registration

namespace Codebook

variable (G : Codebook m q N) (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q)

def gate (L : Nat → Nat) := G.check pm pq d (fun z ↦ Encoder.under (N z) (L z))

def conflict := Slice.conflict d (G.compatible d)

def high (L : Nat → Nat) := Slice.high d (G.compatible d) (G.light d L)

theorem detect : Slice.Detects d (G.gate pm pq d L) (G.light d L) :=
  fun _ _ _ _ _ run hit ↦ G.light_iff pm pq d run hit L

include pm pq in
theorem read : ∃ u, Slice.Detects d u (G.compatible d) :=
  ⟨G.check pm pq d (fun _ _ _ ↦ true),fun _ _ _ _ _ run hit ↦ G.compatible_iff pm pq d run hit⟩

theorem light_sub :
    RealSub q (Slice.part d (G.light d L)) (Slice.part d (G.compatible d)) :=
  fun _ _ _ _ _ _ yes ↦ ⟨yes.1,G.light_compatible d yes.2⟩

theorem compatible_sub :
    RealSub q (Slice.part d (G.compatible d)) (Slice.part d (Slice.clear d)) := by
  intro z k pos _ t run yes
  exact ⟨yes.1,(Slice.clear_iff (d := d) pos run yes.1).mpr (G.full d run yes.1 yes.2)⟩

theorem covers_light : (G.rules pm pq pl d).Adequate d (G.light d L) :=
  fun z k pos le t run hit low ↦ G.adequate pm pq pl d z k pos le t run hit (fun _ ↦ low)

theorem realizes : ((G.rules pm pq pl d).directory d (G.gate pm pq d L) pm pq).Realizes d
    (Slice.part d (G.light d L)) :=
  (G.detect pm pq d).realizes (G.covers_light pm pq pl d) pm pq

noncomputable def exactFlex (S : Setup P bits) (T : FlexCase P bits m q) :=
  (G.rules pm pq pl T.d).flex (G.gate pm pq T.d L) pm pq S T

noncomputable def exactRaw (S : Setup P bits) (A : RawCase P bits m q) :=
  (G.rules pm pq pl A.d).raw (G.gate pm pq A.d L) pm pq S A

noncomputable def exactRoot (S : Setup P bits) (A : RawCase P bits m q) :=
  (G.rules pm pq pl A.d).root (G.gate pm pq A.d L) pm pq S A

end Codebook

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
