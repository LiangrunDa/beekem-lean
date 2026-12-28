module

public import Proofs.BeeKEM.PPT.Frontier.EndControl
public import Proofs.BeeKEM.PPT.Frontier.EndGap

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace EndClient

open Levels FairRows
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits}

theorem raw_play (F : Code) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) (k j z : Nat) :
    rawPlayer q (raw q F D k) j z =
      EndFilter.wrap (test m q F z (clipped q z k)) (rawPlayer q D j z) :=
  EndFilter.realizes _ (fix D j z) (q z+1)

theorem flex_play (F : Code) (T : Tagged P bits m q σ r) (k j z : Nat) :
    flexPlayer (flex F T k) j z =
      fun ids ↦ EndFilter.wrap (test m q F z (clipped q z k)) (flexPlayer T j z ids) :=
  funext fun ids ↦ EndFilter.select _ (fix T j z) ids

variable (d : Nat → Nat) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

theorem filtered_fits (lim : ∀ j z ids, Game.QueryBound (X j z ids) (q z+1)) :
    Scored d hh S f r (fun a j z ids ↦
      EndFilter.wrap (test m q (sieve m q d) z (clipped q z a)) (X j z ids)) := by
  refine ⟨0,?_⟩
  intro z _ k _ hi j ω b t hit
  let G := protocol S hh m q z
  let Y := X j.val z
  let R := (G.derived (f z)).game.run (Y (Derived.tags ω.1)) k (fun _ ↦ b) ω
  let F := test m q (sieve m q d) z k
  have clip : clipped q z k = k := min_eq_left hi
  have eq : t = Public.visible (EndFilter.accept F R) := by
    dsimp only [t, Joint.run]
    rw [clip,EndFilter.actual]
  rw [eq] at hit ⊢
  have pass := ((EndFilter.scored_iff F k R).mp hit).2
  have cap := joint_bound G (f z) Y k ω b (lim j.val z)
  exact (sieve_iff d z k _ cap).mp pass

theorem raw_scored (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) :
    Scored d (q := q) hh S (fun _ ↦ Data.unchanged) r
      (fun a j z _ ↦ rawPlayer q (raw q (sieve m q d) D a) j z) := by
  simp only [raw_play]
  exact filtered_fits d hh S (fun _ ↦ Data.unchanged)
    (fun j z _ ↦ rawPlayer q D j z) (fun j z _ ↦ Actor.originals_limit q (fix D j) z)

theorem flex_scored (T : Tagged P bits m q σ r) :
    Scored d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (fun a ↦ flexPlayer (flex (sieve m q d) T a)) := by
  change Scored _ _ _ _ _ (fun a j z ↦ flexPlayer (flex (sieve m q d) T a) j z)
  simp only [flex_play]
  exact filtered_fits d hh S (fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T) (fun j ↦ Actor.tagged_limit (fix T j))

end EndClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
