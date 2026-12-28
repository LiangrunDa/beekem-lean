module

public import Proofs.BeeKEM.Security.VisibleRouteSquareEnds
public import Proofs.BeeKEM.Security.SelectLevelsRedactCurve

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Pinned (Schedule)
open VisibleRoute

private theorem square_event {U Ω : Type} [DecidableEq U] {P : Suite} {n k q : Nat}
    (fill : P.SK) (D : Data U Ω P n) (f : Transform Ω n) (B : Ω → Veil.Player U P n)
    (lim : ∀ x, Game.QueryBound (B x) (q+1)) (cap : k ≤ q+2) (b : Bool) :
    D.derivedEvent f (fun x ↦ Redact.player fill (Square.plan U k (q+2) 0) (B x)) k b =
      D.derivedEvent f B k b := by
  ext ω
  exact iff_of_eq (congrArg (Game.Accept k true)
    (Square.finish fill D f ω (fun _ ↦ b) (B ω.1) (lim ω.1) cap))

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexSquare (T : Tagged P bits m q σ r) (w : Schedule q) (z a j : Nat) :=
  PublicKeys.flexValue hh S T z (w.win z) (Square.plan (User (m z)) (w.win z) a j)

noncomputable def rawSquare (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (w : Schedule q) (z a j : Nat) :=
  PublicKeys.rawValue hh S q A z (w.win z) (Square.plan (User (m z)) (w.win z) a j)

theorem flex_shift (T : Tagged P bits m q σ r) (w : Schedule q) (z a : Nat) :
    flexSquare hh S T w z a (2*a+1) = flexSquare hh S T w z (a+1) 0 := by
  rw [flexSquare,Square.shift,flexSquare]

theorem raw_shift (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (w : Schedule q) (z a : Nat) :
    rawSquare hh S q A w z a (2*a+1) = rawSquare hh S q A w z (a+1) 0 := by
  rw [rawSquare,Square.shift,rawSquare]

theorem flex_end (T : Tagged P bits m q σ r) (w : Schedule q) (z : Nat) :
    flexSquare hh S T w z (q z+2) 0 = totalFlex hh S T z (w.win z) := by
  unfold flexSquare PublicKeys.flexValue totalFlex Phase.Randomize.avg
  refine congrArg Lottery.Retry.mean (funext fun i ↦ congrArg diff (funext fun b ↦ ?_))
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  exact square_event (S.fill z) (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer T i.val z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix T i.val) z (Derived.tags x)) (w.cap z) b

theorem raw_end (q : Nat → Nat) (A : Phase.Private.Original P bits m σ r)
    (w : Schedule q) (z : Nat) :
    rawSquare hh S q A w z (q z+2) 0 = totalRaw m q h hh S A z (w.win z) := by
  unfold rawSquare PublicKeys.rawValue totalRaw Phase.Randomize.avg
  refine congrArg Lottery.Retry.mean (funext fun i ↦ congrArg diff (funext fun b ↦ ?_))
  have eq := square_event (S.fill z) (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q A i.val z)
    (fun _ ↦ Actor.originals_limit q (fix A i.val) z) (w.cap z) b
  unfold Data.derivedEvent at eq
  rw [Data.original] at eq
  exact congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real eq

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
