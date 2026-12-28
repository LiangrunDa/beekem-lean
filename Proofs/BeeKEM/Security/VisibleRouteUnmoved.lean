module

public import Proofs.BeeKEM.Security.VisibleRouteSecretValue

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open Agreement IdealSecret SingleChallenge Batch.Path MeasureTheory
open Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {fill : ∀ z, (P z).SK} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

section
variable {Ω : Type} {z k : Nat}

theorem FlexStable.actual (ok : FlexStable fill T)
    (D : Data (User (m z)) Ω (P z) (bits z)) (f : Transform Ω (bits z)) (pos : 0 < k)
    (ω : Coins Ω (Bits (bits z))) (w : Nat → Bool) (a j : Nat) (ids : Slot (q z) → (P z).PK) :
    (D.derived f).game.run (player (fill z) a (flexPlayer T j z ids)) k w ω =
      (D.derived f).game.run (flexPlayer T j z ids) k w ω :=
  (ok z _ ids).run D f pos ω w a

theorem RawStable.actual (ok : RawStable fill q A)
    (D : Data (User (m z)) Ω (P z) (bits z)) (f : Transform Ω (bits z)) (pos : 0 < k)
    (ω : Coins Ω (Bits (bits z))) (w : Nat → Bool) (a j : Nat) :
    (D.derived f).game.run (player (fill z) a (rawPlayer q A j z)) k w ω =
      (D.derived f).game.run (rawPlayer q A j z) k w ω :=
  (ok z _).run D f pos ω w a

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem FlexStable.value (ok : FlexStable fill T) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    {z k : Nat} (pos : 0 < k) (a : Nat) :
    flexValue hh S fill T z k a = totalFlex hh S T z k := by
  unfold flexValue totalFlex Phase.Randomize.avg
  apply congrArg mean
  funext i
  apply congrArg diff
  funext b
  apply congrArg (Measure.real (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))))
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true) (ok.actual
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) pos ω (fun _ ↦ b) a i.val (Derived.tags ω.1)))

theorem RawStable.value (ok : RawStable fill q A) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    {z k : Nat} (pos : 0 < k) (a : Nat) :
    rawValue hh S fill A q z k a = totalRaw m q h hh S A z k := by
  unfold rawValue totalRaw Phase.Randomize.avg
  apply congrArg mean
  funext i
  apply congrArg diff
  funext b
  apply congrArg (Measure.real (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))))
  ext ω
  have eq := ok.actual (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged pos ω (fun _ ↦ b) a i.val
  rw [Data.original] at eq
  exact iff_of_eq (congrArg (Game.Accept k true) eq)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
