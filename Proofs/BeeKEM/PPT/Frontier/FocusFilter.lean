module

public import Proofs.BeeKEM.PPT.Frontier.FocusCover
public import Proofs.BeeKEM.PPT.Frontier.FocusAccount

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {Y : Training.Panel.Players P bits m q}

def Once (Y : Training.Panel.Players P bits m q) :=
  ∀ a j z ids, Phase.Private.Single.Once (Y a j z ids)

def Absent (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (Y : Training.Panel.Players P bits m q) : Prop :=
  ∃ l, ∀ z ≥ l, ∀ a j ω b, 1 ≤ a →
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    Game.Accept a true t → ¬ Pending (q z) t

theorem absent_of_size (lim : ∀ a j z ids, Game.QueryBound (Y a j z ids) (q z+1))
    (small : ∃ l, ∀ z ≥ l, m z = 0 ∨ q z ≤ 3) : Absent hh S f Y := by
  obtain ⟨l,sz⟩ := small
  refine ⟨l,?_⟩
  intro z hz a j ω b _ t _ bad
  have len : t.log.length ≤ q z+1 := (lim a j z (Derived.tags ω.1)).length _ _ _ _
  rcases sz z hz with one | few
  · exact Nat.ne_of_gt bad.1 one
  · exact (not_lt.mpr (len.trans (Nat.succ_le_succ few))) bad.2.1

theorem absent_of_add (none : ∃ l, ∀ z ≥ l, ∀ a j ω b, 1 ≤ a →
    let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
    Game.Accept a true t → addCount t.log = 0) :
    Absent hh S f Y := by
  obtain ⟨l,ok⟩ := none
  refine ⟨l,?_⟩
  intro z hz a j ω b pos t hit bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,add⟩ := bad
  exact List.countP_eq_zero.mp (ok z hz a j ω b pos hit) _ add rfl

theorem event (once : Once Y) (a j z : Nat) (b : Bool) :
    {ω | let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
         Game.Accept a true t ∧ ¬ (focusBook m q).Pass j z a t} =
    {ω | let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
         Game.Accept a true t ∧ Pending (q z) t ∧ ¬ (focusBook m q).Pass j z a t} := by
  ext ω
  exact ⟨fun e ↦ ⟨e.1,pending hh S f Y a j z ω b (once a j z) e.1 e.2,e.2⟩,
    fun e ↦ ⟨e.1,e.2.2⟩⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem Absent.small (absent : Absent hh S f Y) (once : Once Y) (r : Nat → Nat) :
    UniformSmall (Residual.magnitude (compensate q ((focusBook m q).residual hh S f r Y))) := by
  obtain ⟨l,ok⟩ := absent
  apply UniformSmall.iff_accuracy.mpr
  intro d
  refine ⟨l,fun z hz k pos ↦ ?_⟩
  have none (j : Nat) (b : Bool) :
      {ω | let a := Phase.cap (q z + 1) k
           let t := Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b
           Game.Accept a true t ∧ ¬ (focusBook m q).Pass j z a t} = ∅ := by
    rw [event once]
    apply Set.eq_empty_of_forall_notMem
    exact fun ω e ↦ ok z hz _ j ω b (Phase.cap_pos _ pos) e.1 e.2.1
  have zero : (focusBook m q).residual hh S f r Y z k = 0 := by
    unfold Book.residual Phase.Randomize.avg
    refine (congrArg mean (funext fun j ↦ ?_)).trans (mean_const (Phase.Private.positive r z) 0)
    simp [Book.lost, BatchFit.Prune.Cap.amount, none, diff]
  simp [Residual.magnitude, compensate, zero]

end Focus

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
