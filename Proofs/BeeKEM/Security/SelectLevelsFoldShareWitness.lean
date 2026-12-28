module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

variable {W : Law m}

def Witness (W : Law m) (q : Nat → Nat) (a b z : Nat)
    (e : Nat → Point (m z) (q z) → Prop) :=
  (∀ k t, e k t → eligible m q z k t) ∧
  (∃ k, 1 ≤ k ∧ k ≤ q z+2 ∧ 1 < (z : ℝ≥0∞)^a * (weighted W q z k).value (e k)) ∧
  ∀ k, Thin W q b z k (e k)

theorem witnesses (no : ¬ Local W q) :
    ∃ (a : Nat) (Z : Nat → Nat), ∀ b, b+1 ≤ Z b ∧ ∃ e, Witness W q a b (Z b) e := by
  unfold Local Frequent at no
  push Not at no
  obtain ⟨a,fail⟩ := no
  have each (b : Nat) : ∃ z, b+1 ≤ z ∧ ∃ e, Witness W q a b z e := by
    obtain ⟨z,start,k,pos,le,s,sub,big,low⟩ := fail b (b+1)
    let e := fun (j : Nat) (t : Point (m z) (q z)) ↦ j = k ∧ s t
    rw [Nat.cast_pow] at big
    refine ⟨z,start,e,?_,⟨k,pos,le,?_⟩,?_⟩
    · rintro j t ⟨rfl,yes⟩
      exact sub t yes
    · simpa only [e,true_and] using big
    intro j c
    by_cases eq : j = k
    · subst j
      rw [← Nat.cast_pow]
      exact (mul_le_mul_right ((weighted W q z k).mono fun _ h ↦ ⟨h.1.2,h.2⟩) _).trans (low c)
    simp [e,eq,(weighted W q z j).empty]
  exact ⟨a,Classical.skolem.mp each⟩

theorem obstruction (no : ¬ Local W q) :
    ∃ p : Event m q, Diffuse W p ∧ ¬ UniformSmall (rate W p) := by
  obtain ⟨a,Z,bad⟩ := witnesses no
  have each (z : Nat) : ∃ e, (∃ b, Z b = z ∧ Witness W q a b z e) ∨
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
    simp [eq,(weighted W q z k).empty]
  intro small
  obtain ⟨l,below⟩ := small.accuracy a
  rcases atZ (Z l) with ⟨_,_,w⟩|⟨_,absent⟩
  · obtain ⟨k,pos,le,large⟩ := w.2.1
    have hi := below (Z l) (Nat.le_of_succ_le (bad l).1) k pos
    rw [rate,show clipped q (Z l) k = k from min_eq_left le] at hi
    exact large.not_ge hi
  exact absent l rfl

theorem Detectable.local_of (pq : PolyBound q) (ok : Detectable W q) : Local W q := by
  by_contra no
  obtain ⟨p,small,big⟩ := obstruction no
  exact big ((rate_iff _ _ pq).mpr (ok p small))

theorem local_iff (pq : PolyBound q) : Local W q ↔ Directories W q :=
  ⟨fun h ↦ h.directories pq,fun h ↦ (h.detectable pq).local_of pq⟩

theorem detectable_iff (pq : PolyBound q) : Detectable W q ↔ Directories W q :=
  ⟨fun h ↦ (h.local_of pq).directories pq,fun h ↦ h.detectable pq⟩

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
