module

public import Proofs.BeeKEM.PPT.Frontier.ScreenStable

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Levels Levels.Family Agreement
open Oracle.RandomBits (clipped clipped_le clipped_pos)

namespace ScreenLog

open Common
open Pieces (Each Printed)
open BatchFit.Prune.Filtered.VCD.Input

variable {P : Nat → Suite} {bits m q r h : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {u : Plan m r} {z k e j : Nat}
    {D : Phase.Private.Original P bits m σ r} {T : Tagged P bits m q σ r}
    {hh : ∀ z, 0 < h z}

open MeasureTheory
open Levels.Family.Disclosure.Reads
open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

variable {f : Setting P bits m q h} {A : Side P bits m q} {B : Nat → Side P bits m q}

def Implements (S : Setup P bits) (u : Plan m r) (A : Side P bits m q)
    (B : Nat → Side P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t : Fin (Phase.Private.count r z),
    B k t.val z = fun ids ↦ Veil.guard (u z k t) k
      (Redact.overlay (S.fill z) k (A t.val z ids))

theorem current (lo : 1 ≤ k) (hi : k ≤ q z+2) : (PPT.window q k).win z = k := by
  change clipped q z (max 1 k) = _
  rw [max_eq_right lo]
  exact min_eq_left hi

theorem raw_implements (S : Setup P bits) (q : Nat → Nat) (u : Plan m r)
    (D : Phase.Private.Original P bits m σ r) :
    Implements (q := q) S u (fun j z _ ↦ rawPlayer q D j z)
      (fun a j z _ ↦ rawPlayer q (raw S q u D a) j z) := by
  intro z k lo hi t
  funext ids
  simp only [raw_play, current lo hi]

theorem flex_implements (S : Setup P bits) (u : Plan m r) (T : Tagged P bits m q σ r) :
    Implements S u (flexPlayer T) (fun a ↦ flexPlayer (flex S u T a)) := by
  intro z k lo hi t
  simp only [flex_play, current lo hi]

def Ideal (hh : ∀ z, 0 < h z) (S : Setup P bits) (f : Setting P bits m q h)
    (u : Plan m r) (A : Side P bits m q) (X : PublicEvent m) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (t : Fin (Phase.Private.count r z)) ω,
    let y := Joint.run k (Phase.Private.protocol S hh m q z) (f z) (A t.val z) ω false
    Game.Accept k true y → X z k (masked (u z k t) y)

def Covered (q : Nat → Nat) (e j : Nat) : PublicEvent m :=
  fun z k ↦ Each (q z) k e (trialsBase j z)

def Few (q : Nat → Nat) (e : Nat) : PublicEvent m :=
  fun z k t ↦ Common.clear (q z) (Common.all (m z)) k t = true ∧
    (Scan.leaks t.log).toFinset.card ≤ e

theorem Ideal.covered (ok : Stable hh S f u A) (few : Ideal hh S f u A (Few q e)) (j : Nat) :
    Ideal hh S f u A (Covered q e j) := by
  intro z k lo hi a ω t hit
  obtain ⟨clean,budget⟩ := few z k lo hi a ω hit
  have yes := (ok.accept lo hi a ω false).mpr hit
  have eq := ok.aligned lo hi a ω false yes
  apply each_of_few _ _ clean budget
  · rw [← eq]
    exact Replayed.derived _ _ _ _ _ _ _
  · rw [← eq]
    exact (Timing.real_log_derived _ _ _ _ _ _).toEntryLog

theorem Ideal.printed (ok : Stable hh S f u A) (acts : Implements S u A B)
    (seen : Ideal hh S f u A (Covered q e j)) :
    Printed e (trialsBase j) hh S f r B := by
  intro z k lo hi a ω t hit
  have eq : t = outer hh S f u A z k a ω false := by
    unfold t
    rw [acts _ _ lo hi]
    rfl
  rw [eq] at hit ⊢
  rw [ok.aligned lo hi a ω false hit]
  exact seen z k lo hi a ω ((ok.accept lo hi a ω false).mp hit)

end ScreenLog

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
