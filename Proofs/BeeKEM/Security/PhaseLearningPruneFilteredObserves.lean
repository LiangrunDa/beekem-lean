module

public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredCharges

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Profile Feature Online)
open HeldOut (Trace)
open Pack.Keyed (Policy)
variable {P : Suite} {m q h n B W w t k : Nat}

variable {Ω : Type} (D : Data (User m) Ω P n) (g : Transform Ω n)
    (B : Ω → Wide.Player P n m) {N : Nat} (J : Partition (q+1) N)
    (U : Fin N → Ω → Common.Access m) (k : Nat)

def Observes (use : Common.Access m) (lo hi : Nat) :
    Nat → Play (User m) P n → Prop
  | _, .stop _ => True
  | j, .ask r next =>
    (lo ≤ j → j < hi → ∀ u c, r = .challenge u c → use u c ≠ true →
      ∀ z w, next (.inr (some z)) = next (.inr (some w))) ∧
      ∀ y, Observes use lo hi (j+r.cost) (next y)

variable {use : Common.Access m} {lo hi : Nat}

theorem Observes.of_reads {a : Play (User m) P n}
    (old : Public.ReadsOnly (fun u c ↦ use u c = true) a) (j : Nat) :
    Observes use lo hi j a := by
  induction a generalizing j with
  | stop => trivial
  | ask _ _ ih => exact ⟨fun _ _ ↦ old.1,fun y ↦ ih y (old.2 y) _⟩

theorem Observes.wrap_reads {a : Play (User m) P n} {j : Nat} (reads : Observes use lo hi j a)
    (p : Fin lo → Bits n) (g : Seen (User m) P) (qs : List (Query (User m))) :
    Public.ReadsOnly (fun u c ↦ use u c = true) (wrap k hi p g qs j a) := by
  induction a generalizing g qs j with
  | stop => rw [wrap]; trivial
  | ask r next ih =>
    rw [wrap]
    constructor
    · intro u c eq off z w
      cases r <;> simp only [send] at eq
      all_goals try contradiction
      split at eq <;> try contradiction
      rename_i h
      obtain ⟨rfl,rfl⟩ := Request.challenge.inj eq
      simp only [advance,record,respond]
      split
      · rfl
      · rw [reads.1 h.1 h.2 _ _ rfl off z w]
    · intro y
      exact ih _ (reads.2 _) _ _

def OriginalReads : Prop :=
  ∀ i x y, Observes (U i x) (J.left i) (J.right i) 0 (B x y)

theorem OriginalReads.stage (ok : OriginalReads B J U) : StageReads B J U k :=
  fun i _ x y ↦ (ok i x y).wrap_reads k _ _ _

theorem OriginalReads.of_reads (reads : ∀ i x, Reads (U i x) (B x)) :
    OriginalReads B J U := fun i x y ↦ Observes.of_reads (reads i x y) _

theorem OriginalReads.all :
    OriginalReads B J (fun _ _ ↦ Common.all m) :=
  OriginalReads.of_reads _ _ _ fun _ x ↦ by
    simpa only [Reads,Common.all,eq_self] using Public.Reads.all (B x)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Selective
