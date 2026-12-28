module

public import Proofs.BeeKEM.PPT.Frontier.LitBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Levels Agreement
open Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Lottery.Retry (mean)

private theorem stable_event {P : Suite} {Ω σ : Type} {m n q k : Nat}
    {fill : P.SK} {C : Ω → Actor (User m) (Response (User m) P n) σ}
    (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ok : ∀ x, VisibleRoute.Secret.Stable fill (C x) q)
    (pos : 1 ≤ k) (a : Nat) (b : Bool) :
    D.derivedEvent f (fun x ↦ VisibleRoute.Secret.player fill a ((C x).player q)) k b =
      D.derivedEvent f (fun x ↦ (C x).player q) k b := by
  ext ω
  rw [Data.derivedEvent, Data.derivedEvent, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    (ok ω.1).run D f pos ω (fun _ ↦ b) a]

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem flex_stable (hh : ∀ z, 0 < h z) (S : Setup P bits) (T : Tagged P bits m q σ r)
    (ok : VisibleRoute.Secret.FlexStable S.fill T) (z k a : Nat) (pos : 1 ≤ k) :
    VisibleRoute.Secret.flexValue hh S S.fill T z k a = totalFlex hh S T z k := by
  unfold totalFlex Phase.Randomize.avg VisibleRoute.Secret.flexValue
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.flexTotal, flexPlayer, Actor.tagged, fix_eq]
  apply congrArg diff
  funext b
  exact congrArg (Measure.real (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))))
    (stable_event (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
      (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ ok z i (Derived.tags x)) pos a b)

theorem raw_stable (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat)
    (ok : VisibleRoute.Secret.RawStable S.fill q D) (z k a : Nat) (pos : 1 ≤ k) :
    VisibleRoute.Secret.rawValue hh S S.fill D q z k a = totalRaw m q h hh S D z k := by
  unfold totalRaw Phase.Randomize.avg VisibleRoute.Secret.rawValue
  apply congrArg mean
  funext i
  dsimp only
  rw [Residual.rawTotal, rawPlayer, Actor.originals, fix_eq]
  apply congrArg diff
  funext b
  have eq := stable_event (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ ok z i) pos a b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (Measure.real (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))) eq

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient
