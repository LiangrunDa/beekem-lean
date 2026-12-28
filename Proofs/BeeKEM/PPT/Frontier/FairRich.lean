module

public import Proofs.BeeKEM.PPT.Frontier.FairTouched
public import Proofs.BeeKEM.PPT.Frontier.FairCount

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

namespace FairRows

variable {m q r : Nat → Nat} {z : Nat}

theorem dense_touched (j : Fin (Phase.Private.count r z)) (k : Nat)
    (t : Transcript (User (m z))) (re : Replayed t)
    (clear : Common.clear (q z) (Common.all (m z)) k t = true) :
    Lottery.Retry.Dense (2^(touched (q z) t.log).card) ((sampler m q r).probe z j k t) := by
  obtain ⟨R,valid⟩ := Common.clear_iff.mp clear
  apply dense _ _ (encode R)
  intro w h
  apply probe j k t re
  exact valid_of_touched (by rw [flags_encode]; exact valid) h

theorem monotone {n d e : Nat} {p : Fin n → Bool} (ok : Lottery.Retry.Dense d p)
    (le : d ≤ e) : Lottery.Retry.Dense e p :=
  Nat.le_trans ok (Nat.mul_le_mul_right _ le)

theorem front_replayed {M Q H n : Nat} {P : Suite}
    (G : Data (User M) (Draw P M Q H) P n) (f : Transform (Draw P M Q H) n)
    (A : Derived.Tagged P n M Q) (k : Nat) (ω : Coins (Draw P M Q H) (Bits n)) (b : Bool) :
    Replayed (Last.front k (Joint.run k G f A ω b)) := by
  unfold Joint.run
  rw [← Last.front_eq G f k ω (fun _ ↦ b) _ k]
  exact Replayed.derived _ _ _ _ _ _ _

theorem front_length {M Q H n : Nat} {P : Suite}
    (G : Data (User M) (Draw P M Q H) P n) (f : Transform (Draw P M Q H) n)
    (A : Derived.Tagged P n M Q) (k : Nat) (ω : Coins (Draw P M Q H) (Bits n)) (b : Bool)
    (lim : ∀ ids, Game.QueryBound (A ids) (Q+1)) :
    (Last.front k (Joint.run k G f A ω b)).log.length ≤ Q+1 := by
  have e : (Joint.run k G f A ω b).log.length ≤ Q+1 := (lim (Derived.tags ω.1)).length _ _ _ _
  exact (Agreement.Observe.Windows.latest_pre k _).length_le.trans e

variable {P : Nat → Suite} {bits h d : Nat → Nat}
    {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

def Clear (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) ω,
    let t := Last.front k (Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false)
    Common.clear (q z) (Common.all (m z)) k t = true

theorem rich_of_clear (lim : ∀ j z ids, Game.QueryBound (X j z ids) (q z+1))
    (short : ∀ z, 2^(q z+1) ≤ d z)
    (clear : Clear hh S f r X) : (sampler m q r).Rich d hh S f X := by
  intro z k pos hi j ω
  have len := front_length (protocol S hh m q z) (f z) (X j.val z) k ω false (lim j.val z)
  apply monotone (dense_touched j k _ (front_replayed _ _ _ _ _ _) (clear z k pos hi j ω))
  exact (Nat.pow_le_pow_right (by decide) ((touched_le _ _).trans len)).trans (short z)

end FairRows

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
