module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchPosition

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

theorem separates (run : Replay.RealLog q hh k t) : Instant.Separate t := by
  cases run with
  | mk K a f x y w B limit room inj =>
    exact Instant.separate_of_aligned (Roster.aligned_derived
      (generate m q h hh K a) k (x,y) w B f)

theorem prior (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (on : Sum.inl b ∈ roster i t) (pos : 0 < e) (mem : e ∈ t.dag.atEvent (i.val+1))
    (rot : Query.update b e ∈ t.log) :
    e < Scan.lastAdd t.log (t.dag.atEvent (i.val+1)) b := by
  have seen := mem_rotations.mpr ⟨mem,rot⟩
  rw [← Renewal.target_prefix run up on] at seen
  have le := (Renewal.mem_earlier.mp seen).2.2
  by_contra! no
  have eq := le.antisymm no
  obtain ⟨_,y,add⟩ := Exposure.last_event (t := t) (pos.trans_le le)
  rw [← eq] at add
  exact separates run b y e pos rot add

theorem different (run : Replay.RealLog q hh k t) (rot : Query.update x (i.val+1) ∈ t.log)
    (on : Sum.inl b ∈ roster i t) : b ≠ x := by
  rintro rfl
  have early := prior run ⟨b,rot⟩ on (Nat.zero_lt_succ _) (mem_insert_self ..) rot
  exact early.not_ge (Instant.add_earlier (separates run) (Nat.zero_lt_succ _) rot).le

theorem duo_initial (few : m ≤ 1) (run : Replay.RealLog q hh 1 t)
    (hit : Screen.Accept 1 i.val t) (mark : Mark hh p i t a) :
    a.1 = none ∧ a.2.2.2.2 = 0 ∧ (Scan.leaks t.log)[a.2.1.val]? = some (a.2.2.1,∅) ∧
    roster i t = {.inl a.2.2.1,.inr i} := by
  rcases mark.2 with ⟨yes,r,empty,on⟩ | ⟨j,_,_,_,old⟩
  · refine ⟨yes,r,empty,?_⟩
    have live : Sum.inl a.2.2.1 ∈ roster i t := by
      rw [← run.duo_roster few hit.2.2]
      exact mem_chosen.mpr on
    have rot : Sum.inr i ∈ roster i t := by
      rw [← run.duo_roster few hit.2.2]
      exact mem_toRight.mp (LeafChoice.self_row hh i t)
    have sub : ({Sum.inl a.2.2.1, Sum.inr i} : Finset (Neighborhood.Coord m q)) ⊆ roster i t :=
      insert_subset live (singleton_subset_iff.mpr rot)
    exact (eq_of_subset_of_card_le sub (card_image_le.trans
      (((members_le i t).trans (Nat.succ_le_succ few)).trans (by simp)))).symm
  have bad := old.extra run hit
  rw [run.duo_extra few hit.2.2] at bad
  exact (notMem_empty _ bad).elim

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
