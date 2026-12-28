module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachLimit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}

def Witness (W : Law m) (d : Target.Selectors m q) (a b z : Nat)
    (e : Nat → Transcript (User (m z)) → Prop) :=
  (∀ k t, e k t → event d z k t) ∧
  (∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ 1 < (z : ℝ≥0∞)^a * (W z k).value (e k)) ∧
  ∀ k, Thin W d b z k (e k)

theorem witnesses (no : ¬ Local W d) :
    ∃ (a : Nat) (Z : Nat → Nat), ∀ b, b+1 ≤ Z b ∧ ∃ e, Witness W d a b (Z b) e := by
  unfold Local Frequent at no
  push Not at no
  obtain ⟨a,fail⟩ := no
  have each (b : Nat) : ∃ z, b+1 ≤ z ∧ ∃ e, Witness W d a b z e := by
    obtain ⟨z,start,k,pos,le,s,sub,big,low⟩ := fail b (b+1)
    let e := fun (j : Nat) (t : Transcript (User (m z))) ↦ j = k ∧ s t
    rw [Nat.cast_pow] at big
    refine ⟨z,start,e,?_,⟨k,pos,le,?_⟩,?_⟩
    · rintro j t ⟨rfl,yes⟩
      exact sub t yes
    · simpa only [e,true_and] using big
    intro j c
    by_cases eq : j = k
    · subst j
      rw [← Nat.cast_pow]
      exact (mul_le_mul_right ((W z k).mono fun _ h ↦ ⟨h.1.2,h.2⟩) _).trans (low c)
    simp [e,eq,(W z j).empty]
  exact ⟨a,Classical.skolem.mp each⟩

theorem obstruction (no : ¬ Local W d) :
    ∃ p, Diffuse W d p ∧ ¬ UniformSmall (mass q W p) := by
  obtain ⟨a,Z,bad⟩ := witnesses no
  have each (z : Nat) : ∃ e, (∃ b, Z b = z ∧ Witness W d a b z e) ∨
      (e = (fun _ _ ↦ False) ∧ ∀ b, Z b ≠ z) := by
    by_cases active : ∃ b, Z b = z
    · obtain ⟨b,rfl⟩ := active
      obtain ⟨e,yes⟩ := (bad b).2
      exact ⟨e,.inl ⟨b,rfl,yes⟩⟩
    exact ⟨fun _ _ ↦ False,.inr ⟨rfl,not_exists.mp active⟩⟩
  choose p atZ using each
  refine ⟨p,⟨?_,Sparse.small ?_⟩,?_⟩
  · intro z k t
    rcases atZ z with ⟨_,_,w⟩|⟨eq,_⟩
    · exact w.1 k t
    simp [eq]
  · intro n
    refine ⟨(Finset.range n).sup Z + 1,fun z hz k _ _ ↦ ?_⟩
    rcases atZ z with ⟨b,eq,w⟩|⟨eq,_⟩
    · have le : n ≤ b := by
        by_contra! lt
        have := Finset.le_sup (f := Z) (Finset.mem_range.mpr lt)
        omega
      exact (w.2.2 k).mono (by omega) le
    intro c
    simp [eq,(W z k).empty]
  intro small
  obtain ⟨l,below⟩ := small.accuracy a
  rcases atZ (Z l) with ⟨_,_,w⟩|⟨_,absent⟩
  · obtain ⟨k,pos,le,large⟩ := w.2.1
    have hi := below (Z l) (Nat.le_of_succ_le (bad l).1) k pos
    rw [mass,show clipped q (Z l) k = k from min_eq_left le] at hi
    exact large.not_ge hi
  exact absent l rfl

theorem Detectable.local_of (ok : Detectable W d) : Local W d := by
  by_contra no
  obtain ⟨p,small,big⟩ := obstruction no
  exact big (ok p small.1 small.2)

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
