module

public import Proofs.BeeKEM.Security.SelectLevelsTraceAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {r k R : Nat}
    {a : Coord m q} {hh : 0 < h}

def personalRows (i : Slot q) (t : Transcript (User m)) (x : User m) :=
  (t.dag.atEvent (i.val+1)).filter fun j ↦ (x,j) ∈ Scan.updates t.log

theorem mem_personalRows : r ∈ personalRows i t x ↔
    r ∈ t.dag.atEvent (i.val+1) ∧ Query.update x r ∈ t.log := by
  rw [personalRows,mem_filter,Scan.mem_updates]

def lastCoord (i : Slot q) (t : Transcript (User m)) (x : User m) : Coord m q :=
  if someRow : (personalRows i t x).Nonempty then
    .inr (Repeated.slot q ((personalRows i t x).max' someRow)) else .inl x

theorem last_initial (none : ∀ r ∈ t.dag.atEvent (i.val+1), Query.update x r ∉ t.log) :
    lastCoord i t x = .inl x := by
  have no : ¬ (personalRows i t x).Nonempty := by
    rintro ⟨j,mem⟩
    exact none j (mem_personalRows.mp mem).1 (mem_personalRows.mp mem).2
  rw [lastCoord,dite_eq_right no]

theorem last_row (up : Query.update x (j.val+1) ∈ t.log)
    (last : Archive.LastRotation t.dag t.log (i.val+1) x (j.val+1)) :
    lastCoord i t x = .inr j := by
  have mem := mem_personalRows.mpr ⟨last.1,up⟩
  have yes : (personalRows i t x).Nonempty := ⟨_,mem⟩
  have eq : (personalRows i t x).max' yes = j.val+1 := by
    apply le_antisymm _ (le_max' _ _ mem)
    have hit := mem_personalRows.mp (max'_mem _ yes)
    exact last.2 _ hit.1 hit.2
  rw [lastCoord,dite_eq_left yes,eq,slot_number]

def recentAt (i : Slot q) (t : Transcript (User m)) : Coord m q → Bool
  | .inl b => decide (personalRows i t b = ∅)
  | .inr j => Evidence.issued t j && (Scan.updates t.log).all fun z ↦
      decide (z.2 = j.val+1 → Scan.latest t.dag t.log (i.val+1) z.1 z.2 = true)

def recent (i : Slot q) (t : Transcript (User m)) := univ.filter fun a ↦ recentAt i t a = true

theorem mem_recent : a ∈ recent i t ↔ recentAt i t a = true :=
  ⟨fun h ↦ (mem_filter.mp h).2,fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem initial_recent : Sum.inl x ∈ recent i t ↔
    ∀ r ∈ t.dag.atEvent (i.val+1), Query.update x r ∉ t.log := by
  rw [mem_recent]
  simp only [recentAt,decide_eq_true_eq,
    ← not_nonempty_iff_eq_empty,Finset.Nonempty,mem_personalRows,not_exists,not_and]

theorem row_recent : Sum.inr j ∈ recent i t ↔ IsUpdate t.log (j.val+1) ∧
    ∀ b, Query.update b (j.val+1) ∈ t.log →
      Archive.LastRotation t.dag t.log (i.val+1) b (j.val+1) := by
  rw [mem_recent]
  simp only [recentAt,Bool.and_eq_true,Evidence.issued_iff,
    List.all_eq_true,Prod.forall,Scan.mem_updates,decide_eq_true_eq,Scan.latest_iff]
  apply and_congr_right
  intro _
  exact ⟨fun all b up ↦ all b _ up rfl,fun ok b _ up eq ↦ eq ▸ ok b (eq ▸ up)⟩

theorem target_recent (issued : IsUpdate t.log (i.val+1)) :
    Sum.inr i ∈ recent i t :=
  row_recent.mpr ⟨issued,fun _ _ ↦ Archive.LastRotation.self ..⟩

theorem recent_card (i : Slot q) (t : Transcript (User m)) : (recent i t).card ≤ m+1 := by
  have sub : recent i t ⊆ univ.image (lastCoord i t) := by
    rintro (b|j) hit
    · exact mem_image.mpr ⟨b,mem_univ _,last_initial (initial_recent.mp hit)⟩
    obtain ⟨⟨b,up⟩,all⟩ := row_recent.mp hit
    exact mem_image.mpr ⟨b,mem_univ _,last_row up (all b up)⟩
  have le := (card_le_card sub).trans card_image_le
  simpa only [card_univ,User,Fintype.card_fin] using le
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
