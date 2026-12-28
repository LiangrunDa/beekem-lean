module

public import Proofs.BeeKEM.PPT.Frontier.LayerPair

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

open Levels MeasureTheory IdealSecret SingleChallenge Batch.Path
variable {M Q h n : Nat} {D : Suite}
  [MeasurableSpace D.PK] [MeasurableSpace D.SK] [MeasurableSpace D.DK] [MeasurableSpace D.Coins]

def Either (hh : 0 < h) (K : Keys D) (e : D.SK ↪ Bits n)
    (f : Transform (Draw D M Q h) n) (k : Nat) (A : Derived.Tagged D n M Q)
    (i : Wide.Slot Q) (U : Sources D Unit) : Prop :=
  ∀ᵐ x ∂draws U M Q h, ∀ y,
    let t := Groups.transcript hh K e f k A x y
    Screen.Accept k i.val t →
      (Profile.through M h i).leaves.OutsideWallet t.log k ∨
        Profile.Alone i ((generate M Q h hh K e).derivedFinal f (A (Derived.tags x)) k
          (fun _ ↦ false) (x,y))

theorem Either.covers {hh : 0 < h} {K : Keys D} {e : D.SK ↪ Bits n}
    {f : Transform (Draw D M Q h) n} {k : Nat} {A : Derived.Tagged D n M Q}
    {i : Wide.Slot Q} {U : Sources D Unit} (ok : Either hh K e f k A i U)
    (limit : ∀ tags, Game.QueryBound (A tags) (Q+1)) (room : Nat.clog 2 (Q+2) < h) :
    (pairGroups M h k i).Covers hh K e f k A i U := by
  refine ⟨?_,ok.mono fun x good y hit ↦ ?_⟩
  · intro j
    simp only [pairGroups]
    split <;> simp [Profile.through,Profile.only]
  have lim := limit (Derived.tags x)
  let t := Groups.transcript hh K e f k A x y
  have alloc := allocated_derived hh K e f k x y (fun _ ↦ false) _ lim room
  apply (Evidence.actual_valid hh K e f k x y (fun _ ↦ false) _ lim room
    (HeaderLog.equalities_faithful (table x))).mpr
  have iff : prefixOK h k i t = true ↔ (Profile.through M h i).leaves.OutsideWallet t.log k :=
    Inspect.walletOK_iff _ _ _
  have choose : (pairGroups M h k i).profile ((pairGroups M h k i).part i t) =
      if prefixOK h k i t then Profile.through M h i else Profile.only M h i := by
    simp only [pairGroups]
    cases prefixOK h k i t <;> rfl
  by_cases take : prefixOK h k i t = true
  · rw [ite_eq_left take] at choose
    dsimp only [t,Groups.transcript] at choose
    rw [choose]
    exact ⟨Profile.through_sources i alloc,iff.mp take⟩
  · rw [ite_eq_right take] at choose
    dsimp only [t,Groups.transcript] at choose
    rw [choose]
    exact ⟨Profile.only_sources alloc ((good y hit).resolve_left (mt iff.mpr take)),
      Profile.only_wallet (t := t)
        (Timing.actual_derived (generate M Q h hh K e) k (x,y) (fun _ ↦ false)
          (A (Derived.tags x)) f) hit⟩

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
