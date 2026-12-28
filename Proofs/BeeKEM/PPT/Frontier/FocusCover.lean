module

public import Proofs.BeeKEM.PPT.Frontier.FocusRows
public import Proofs.BeeKEM.PPT.Frontier.NoPeer
public import Proofs.BeeKEM.PPT.Frontier.FocusTape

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

section Counting

variable {U R X Ω : Type} (G : Game U Ω X R) (k : Nat) (ω : Ω) (w : Nat → Bool)

theorem count_execute {u : Strategy U R} {c : Nat} (lim : Phase.Private.Single.Within u c)
    (j : Nat) (x : X) : challengeCount (G.execute k ω w j x u).log ≤ c := by
  induction u generalizing j x c with
  | stop => simp [Game.execute]
  | ask r next ih =>
    rw [Game.execute, Transcript.count]
    obtain ⟨le,all⟩ := lim
    exact (Nat.add_le_add_left (ih _ (all _) _ _) _).trans (by omega)

theorem count_run {A : Game.Player U R} (single : Phase.Private.Single.Once A) :
    challengeCount (G.run A k w ω).log ≤ 1 :=
  count_execute G k ω w (single _) _ _

end Counting

variable {M Q : Nat} {t : Transcript (User M)}

def Independent (t : Transcript (User M)) (i : Wide.Slot Q) : Prop :=
  (∀ x, ¬ RosterInitial t.dag t.log i x) ∧
  (∀ j : Wide.Slot Q, ¬ RosterRow t.dag t.log i j)

theorem sole (one : M = 0) (t : Transcript (User M)) (i : Wide.Slot Q) : Independent t i := by
  subst M
  constructor
  · rintro x ⟨⟨a,_,ne,_⟩,_⟩
    exact ne (Fin.ext (by omega))
  · rintro j ⟨a,x,_,ne,_⟩
    exact ne (Fin.ext (by omega))

def Pending (Q : Nat) (t : Transcript (User M)) : Prop :=
  0 < M ∧ 4 < t.log.length ∧ (∃ x l, Query.compromise x l ∈ t.log) ∧
  ∃ i : Wide.Slot Q, Targets (Common.all M) t.log i ∧ ¬ Independent t i ∧
    ∃ e ∈ t.dag.past (i.val+1), ∃ u v, Query.add u v e ∈ t.log

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (Y : Training.Panel.Players P bits m q) (a j z : Nat)
    (ω : Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (b : Bool)

local notation "tr" => Joint.run a (protocol S hh m q z) (f z) (Y a j z) ω b

theorem count (once : ∀ ids, Phase.Private.Single.Once (Y a j z ids)) :
    challengeCount (tr).log ≤ 1 :=
  count_run ((protocol S hh m q z).derived (f z)).game a ω (fun _ ↦ b) (once _)

theorem pending (once : ∀ ids, Phase.Private.Single.Once (Y a j z ids))
    (hit : Game.Accept a true (tr)) (miss : ¬ (focusBook m q).Pass j z a (tr)) :
    Pending (q z) (tr) := by
  have re : Replayed (tr) := Replayed.derived _ _ _ _ _ _ _
  have log : Timing.EntryLog (tr).dag (tr).log := Timing.entries_derived _ _ _ _ _ _
  have leak : ∃ x l, Query.compromise x l ∈ (tr).log := by
    by_contra! clean
    exact miss (focus_pass_clean j re clean)
  have dep : ∃ i : Wide.Slot (q z), Targets (Common.all (m z)) (tr).log i ∧
      ¬ Independent (tr) i := by
    by_contra! free
    exact miss (focus_pass j re log hit (count hh S f Y a j z ω b once) free)
  obtain ⟨i,target,peer⟩ := dep
  refine ⟨Nat.pos_of_ne_zero (fun zero ↦ peer (sole zero _ _)),?_,leak,i,target,peer,?_⟩
  · by_contra! len
    exact peer (NoPeer.of_four hh S f Y a j z ω b i target len leak)
  · by_contra! none
    exact peer (NoPeer.of_past hh S f Y a j z ω b i none)

end Focus

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
