module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchTips

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

open TracePlan
open Instant (Ledger Mark OldRead)
open AncestorCheck (Token)

variable {hh : 0 < h} {e : Nat} {a : Token m q}

noncomputable def author (p : Instant.Rule (User m)) (e : Nat) : User m :=
  if found : ∃ x, p x e = true then found.choose else 0

noncomputable def next (p : Instant.Rule (User m)) (x : User m) : Nat := by
  classical
  exact if found : ∃ e, 0 < e ∧ p x e = true then found.choose else 0

noncomputable def other (x : User m) : User m :=
  if found : ∃ y, y ≠ x then found.choose else 0

theorem Matching.author_eq (ok : Matching p) (pos : 0 < e) (yes : p x e = true) :
    author p e = x := by
  have found : ∃ x, p x e = true := ⟨_,yes⟩
  rw [author,dite_eq_left found]
  exact ok.2 _ _ _ pos found.choose_spec yes

theorem Matching.next_eq (ok : Matching p) (pos : 0 < e) (yes : p x e = true) :
    next p x = e := by
  classical
  have found : ∃ e, 0 < e ∧ p x e = true := ⟨_,pos,yes⟩
  rw [next,dite_eq_left found]
  exact ok.1 _ _ _ found.choose_spec.1 pos found.choose_spec.2 yes

theorem other_eq (few : m ≤ 1) (ne : b ≠ x) : other x = b := by
  have found : ∃ y, y ≠ x := ⟨_,ne⟩
  rw [other,dite_eq_left found]
  exact two_users few _ _ _ found.choose_spec ne

structure Positions (p : Instant.Rule (User m)) (i : Slot q) (t : Transcript (User m)) : Prop where
  hit : Screen.Accept 1 i.val t
  writes : Query.update (author p (i.val+1)) (i.val+1) ∈ t.log
  sender : next p (author p (i.val+1)) = i.val+1
  tips : ∀ x, last i t x = 0 ∨ last i t x = next p x
  preloaded : ∀ x, Query.compromise x ∅ ∈ t.log
  reads : ∀ x e, 0 < e → Query.update x e ∈ t.log →
    (Query.compromise x (t.dag.atEvent e) ∈ t.log ↔ e ≠ next p x)

theorem positions (ok : Matching p) (ledger : Ledger p (Reserve.ids m) t)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept 1 i.val t) :
    Positions p i t := by
  obtain ⟨y,up⟩ := hit.2.2
  have on := writer ledger log hit up
  have eq := ok.author_eq (Nat.zero_lt_succ _) on
  refine ⟨hit,eq.symm ▸ up,by rw [eq]; exact ok.next_eq (Nat.zero_lt_succ _) on,
    fun x ↦ ?_,fun x ↦ ledger.registered _ (Reserve.ids_mem x),fun x e pos rot ↦ ?_⟩
  · exact (Nat.eq_zero_or_pos _).imp_right fun pos ↦ (ok.next_eq pos (forced ledger log hit pos)).symm
  constructor
  · intro leak eq'
    rcases ledger.only x _ leak with no | ⟨f,pf,read,_,same⟩
    · have issue : e ∈ t.dag.atEvent e := mem_insert_self ..
      rw [no] at issue
      exact notMem_empty _ issue
    have zero : 0 < next p x := eq' ▸ pos
    have yes : p x (next p x) = true := by
      classical
      by_cases found : ∃ e, 0 < e ∧ p x e = true
      · rw [next,dite_eq_left found]
        exact found.choose_spec.2
      rw [next,dite_eq_right found] at zero
      exact (Nat.lt_irrefl _ zero).elim
    have ef : e = f := by
      have a : e ∈ t.dag.atEvent f := same ▸ (mem_insert_self _ _ : e ∈ t.dag.atEvent e)
      have b : f ∈ t.dag.atEvent e := same.symm ▸ (mem_insert_self _ _ : f ∈ t.dag.atEvent f)
      exact (Cone.le_event a).antisymm (Cone.le_event b)
    rw [← eq',ef,read] at yes
    contradiction
  intro ne
  exact ledger.all x e rot pos (Bool.eq_false_iff.mpr fun yes ↦ ne (ok.next_eq pos yes).symm)

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
