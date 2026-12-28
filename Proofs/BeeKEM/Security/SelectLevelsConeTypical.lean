module

public import Proofs.BeeKEM.Security.SelectLevelsConeLabels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace History

open Attention Concentration
open Replay.Mixed (Seed encode)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {f : Label m σ} {C : Catalog σ} {a b : Nat}

theorem small_listed (q : Nat → Nat) (W : Law m) (f : Label m σ) (C : Catalog σ) (a : Nat) :
    ∃ b, Accuracy a (mass q W (omitted (listed f C) (common W f b))) := by
  obtain ⟨b,l,le⟩ := C.poly
  refine ⟨a+b,max 1 l,fun z hz k _ ↦ ?_⟩
  obtain ⟨pos,late⟩ := max_le_iff.mp hz
  rw [← Nat.cast_pow]
  have num := (C.size z (clipped q z k)).trans (le z late)
  have bound := Nat.mul_le_mul_left (z^a) num
  rw [← pow_add] at bound
  exact normalized bound (pow_pos pos _)

theorem Typical.frequent (ok : Typical q W p f) : FrequentValues q W p f := by
  intro a
  obtain ⟨C,few⟩ := ok (a+1)
  obtain ⟨b,small⟩ := small_listed q W f C (a+1)
  refine ⟨b,(few.add small).mono fun z k _ ↦ ?_⟩
  let j := clipped q z k
  refine ((W z j).mono ?_).trans ((W z j).union_le (omitted p (listed f C) z j)
    (omitted (listed f C) (common W f b) z j))
  intro t h
  exact or_iff_not_imp_left.mpr fun yes ↦ ⟨Classical.byContradiction fun no ↦ yes ⟨h.1,no⟩,h.2⟩

theorem typical_iff : Typical q W p f ↔ FrequentValues q W p f :=
  ⟨Typical.frequent,FrequentValues.typical⟩

theorem Typical.mono (ok : Typical q W p f) (sub : ∀ z k t, r z k t → p z k t) :
    Typical q W r f := by
  intro a
  obtain ⟨C,few⟩ := ok a
  exact ⟨C,few.mono (mass_mono fun z k _ _ t h ↦ ⟨sub z k t h.1,h.2⟩)⟩

theorem typical_of_cover (q : Nat → Nat) (W : Law m) (C : Catalog σ)
    (cover : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, p z k t → listed f C z k t) :
    Typical q W p f := by
  refine fun _ ↦ ⟨C,0,fun z _ k pos ↦ ?_⟩
  let j := clipped q z k
  have eq : omitted p (listed f C) z j = fun _ ↦ False :=
    funext fun t ↦ propext (iff_false_intro fun h ↦ h.2
      (cover z j (clipped_pos q z pos) (clipped_le q z k) t h.1))
  rw [mass,eq,(W z j).empty,mul_zero]
  exact zero_le_one

end History

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
