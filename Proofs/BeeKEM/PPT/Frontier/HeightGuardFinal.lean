module

public import Proofs.BeeKEM.PPT.Frontier.HeightGuardChance

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HeightGuard

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private
open Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (D : Phase.Private.Original P bits m σ r) (T : Phase.Private.Tagged P bits m q σ r)
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)

include pm pq room small

theorem raw : RawReliable S hh D q := by
  refine ⟨_,simultaneous S hh pm pq room small,fun z k _ w ↦ ?_⟩
  apply Phase.Private.bound
  intro x bad all
  let act := (Phase.Private.read D z x.1).value
  have good := (all x.2.2 k w (act.player (q z+1)) (act.queryBound _)).1
  simp only [rawGame,rawActor,run] at bad
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

theorem flex : FlexReliable S hh T := by
  refine ⟨_,simultaneous S hh pm pq room small,fun z k _ w ↦ ?_⟩
  apply Phase.Private.bound
  intro x bad all
  let act := (Phase.Private.read T z x.1).value
  let ids := Derived.tags x.2.1
  have good := (all x.2.2 k w (Actor.select act ids) (Actor.select_queries act ids)).2
    (Derived.transform (S.enc z) (S.decode z))
  simp only [flexGame,flexActor,run,Source.compiled_run] at bad
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HeightGuard
