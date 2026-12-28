module

public import Proofs.BeeKEM.Security.VisibleRouteExtensionScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Agreement
open Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T B : Tagged P bits m q σ r} {A C : Phase.Private.Original P bits m σ r}

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

variable {hh S}
open Family.Disclosure
open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem TaggedExtension.value (ext : TaggedExtension hh S T B)
    (z k : Nat) (p : Veil.Plan (User (m z))) :
    PublicKeys.flexValue hh S B z k p = totalFlex hh S T z k := by
  rw [← ext.total]
  unfold PublicKeys.flexValue totalFlex Phase.Randomize.avg
  apply congrArg mean
  funext i
  have same (ids : Slot (q z) → (P z).PK) :
      Redact.player (S.fill z) p (flexPlayer B i.val z ids) = flexPlayer B i.val z ids :=
    (ext.only z i.val ids).independent _ _
  simp only [same,Residual.flexTotal]

theorem OriginalExtension.value (ext : OriginalExtension hh S q A C)
    (z k : Nat) (p : Veil.Plan (User (m z))) :
    PublicKeys.rawValue hh S q C z k p = totalRaw m q h hh S A z k := by
  rw [← ext.total]
  unfold PublicKeys.rawValue totalRaw Phase.Randomize.avg
  apply congrArg mean
  funext i
  have same : Redact.player (S.fill z) p (rawPlayer q C i.val z) = rawPlayer q C i.val z :=
    (ext.only z i.val).independent _ _
  simp only [same,Residual.rawTotal]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
