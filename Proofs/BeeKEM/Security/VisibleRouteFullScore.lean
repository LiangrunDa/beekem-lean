module

public import Proofs.BeeKEM.Security.VisibleRouteTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels.Online
open Pinned (Schedule)
open ByRequest.Static

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {u : Many.Test m q}

def FullTest (u : Many.Test m q) :=
  ∀ ⦃z k⦄ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
    u z k i t → Cuts.Full (Varying.positive q z) k i t

variable (pm : PolyBound m) (pq : PolyBound q)

private theorem checked_vote (full : FullTest u) {z k : Nat} {t : Transcript (User (m z))}
    {d : Target.Choice (m z) (q z)} (one : Target.At d 0 t.log)
    (yes : t.guess = true → Many.someSlot u z k t) :
    Transfer.included (fullCheck pm pq) z k t ↔ Cutoff.vote m z k t := by
  refine ⟨fun pass ↦ pass.1.2,fun guess ↦ ?_⟩
  obtain ⟨i,hit,good⟩ := yes guess
  refine ⟨hit.1,?_⟩
  by_contra failed
  have denied : Transfer.excluded (fullCheck pm pq) z k t := ⟨hit.1,failed⟩
  rw [full_eq] at denied
  obtain ⟨j,other,_,bad⟩ := denied
  obtain ⟨_,_,ask⟩ := hit.2.1
  obtain ⟨_,_,see⟩ := other.2.1
  have eq : i = j := Fin.ext (Nat.succ.inj ((one.index ask).2.2.trans (one.index see).2.2.symm))
  exact bad (eq ▸ full good)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_full_score (full : FullTest u) (C : FlexCase P bits m q) (w : Schedule q)
    (yes : Many.Isolated.FlexYes hh S w u C.player) (z : Nat) :
    totalFlex hh S (Pinned.selectFlex pq w (fullCheck pm pq).test C).player z (w.win z) =
      Many.flexGap hh S C.player (Cutoff.vote m) z (w.win z) := by
  refine (Transfer.flex_included hh S (fullCheck pm pq) C.player w.win z).trans ?_
  unfold Many.flexGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ congrArg diff (funext fun bit ↦ ?_))
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  ext ω
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  exact checked_vote pm pq full ((C.before z j.val (Derived.tags ω.1)).run G
    (Derived.transform (S.enc z) (S.decode z)) (w.win z) ω (fun _ ↦ bit)) (yes z j bit ω)

theorem raw_full_score (full : FullTest u) (C : RawCase P bits m q) (w : Schedule q)
    (yes : Many.Isolated.RawYes hh S w u C.player) (z : Nat) :
    totalRaw m q h hh S (Pinned.selectRaw pq w (fullCheck pm pq).test C).player z (w.win z) =
      Many.rawGap hh S C.player q (Cutoff.vote m) z (w.win z) := by
  refine (Transfer.raw_included hh S (fullCheck pm pq) C.player w.win z).trans ?_
  unfold Many.rawGap
  refine congrArg Lottery.Retry.mean (funext fun j ↦ congrArg diff (funext fun bit ↦ ?_))
  apply congrArg (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))).real
  ext ω
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  exact checked_vote pm pq full ((C.before z j.val).run G Data.unchanged (w.win z) ω
    (fun _ ↦ bit)) (yes z j bit ω)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet
