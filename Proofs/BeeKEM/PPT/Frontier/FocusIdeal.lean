module

public import Proofs.BeeKEM.PPT.Frontier.FocusRisk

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

namespace Focus

variable {M Q : Nat} {t : Transcript (User M)}

def Accounted (Q : Nat) (t : Transcript (User M)) : Prop :=
  t.log.length ≤ 4 ∨ (∀ x l, Query.compromise x l ∉ t.log) ∨
  ∀ i : Wide.Slot Q, Targets (Common.all M) t.log i →
    Independent t i ∨ (∀ e ∈ t.dag.past (i.val+1), ∀ u v, Query.add u v e ∉ t.log)

theorem Accounted.denies (ok : Accounted Q t) : ¬ Pending Q t := by
  rintro ⟨_,long,⟨x,l,snap⟩,i,hit,dep,e,past,u,v,join⟩
  rcases ok with few | none | ordered
  · exact (not_lt.mpr few) long
  · exact none x l snap
  · exact (ordered i hit).elim dep fun absent ↦ absent e past u v join

theorem accounted_of_no_add (none : addCount t.log = 0) : Accounted Q t :=
  .inr (.inr fun _ _ ↦ .inr fun _ _ _ _ h ↦ List.countP_eq_zero.mp none _ h rfl)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q}

def Ideal (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ a, 1 ≤ a → a ≤ q z+2 → ∀ (j : Fin (Phase.Private.count r z)) ω,
    let t := Joint.run a (protocol S hh m q z) (f z) (X j.val z) ω false
    Game.Accept a true t → Accounted (q z) t

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem Ideal.small (ok : Ideal hh S f r X) :
    UniformSmall (Residual.magnitude (risk hh S f r X)) := by
  obtain ⟨l,all⟩ := ok
  apply UniformSmall.iff_accuracy.mpr
  intro d
  refine ⟨l,fun z hz k pos ↦ ?_⟩
  have none (j : Fin (Phase.Private.count r z)) : possible hh S f X j.val z k = 0 := by
    unfold possible BatchFit.Prune.Cap.amount
    have empty : {ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z)) |
        ∃ y, let a := Phase.cap (q z+1) k
             let t := Joint.run a (protocol S hh m q z) (f z) (X j.val z) (ω.1,y) false
             Game.Accept a true t ∧ Pending (q z) t} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ω ⟨y,score,pending⟩
      exact (all z hz _ (Phase.cap_pos _ pos) (Phase.cap_le _ _) j (ω.1,y) score).denies pending
    dsimp only at empty ⊢
    rw [empty]
    simp
  simp [Residual.magnitude, risk, Phase.Randomize.avg, none, mean_const (Phase.Private.positive r z)]

end Focus

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
