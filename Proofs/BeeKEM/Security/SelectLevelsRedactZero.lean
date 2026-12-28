module

public import Proofs.BeeKEM.Security.SelectLevelsRedactBlind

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

namespace Disclosure

open Agreement
open Pinned (Schedule)

namespace PublicKeys

theorem transfer {F : Curve m} {t : Amount} (pq : PolyBound q) (each : Disclosure.Single F q)
    (start : WindowSmall q (fun z k ↦ atRow F z k 0 0))
    (finish : ∀ z k, atRow F z k (q z+1) 0 = t z k)
    (cap : ∀ z k, t z k = t z (clipped q z k)) :
    UniformSmall (magnitude t) := by
  have bound := (window_iff q _).mpr (Disclosure.Single.close pq each)
  have close : Residual.Close t (fun z k ↦ atRow F z (clipped q z k) 0 0) := by
    refine bound.mono fun z k _ ↦ ?_
    simp only [magnitude,finish]
    rw [cap z k]
  exact close.transfer ((window_iff q _).mpr start)

theorem localize {F : Curve m} (ok : ∀ s : Schedule q, ∃ G : Curve m, Disclosure.Single G q ∧
    ∀ z p, G z (s.win z) p = F z (s.win z) p) : Disclosure.Single F q := by
  intro s j
  obtain ⟨G,h,eq⟩ := ok s
  simpa only [changeAt,step,atRow,eq] using h s j

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {r : Nat → Nat}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (hh : ∀ z, 0 < h z) (S : Setup P bits)

theorem flex_zero (blind : ∀ z i ids, Redact.Independent (flexPlayer T i z ids)) :
    Disclosure.Single (flexValue hh S T) q := by
  intro w j
  have eq z i ids (p : Veil.Plan (User (m z))) := blind z i ids (S.fill z) p
  simpa only [changeAt,step,atRow,flexValue,eq,sub_self,abs_zero,ENNReal.ofReal_zero] using
    Negligible.zero

theorem raw_zero (blind : ∀ z i, Redact.Independent (rawPlayer q A i z)) :
    Disclosure.Single (rawValue hh S q A) q := by
  intro w j
  have eq z i (p : Veil.Plan (User (m z))) := blind z i (S.fill z) p
  simpa only [changeAt,step,atRow,rawValue,eq,sub_self,abs_zero,ENNReal.ofReal_zero] using
    Negligible.zero

end PublicKeys

end Disclosure

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
