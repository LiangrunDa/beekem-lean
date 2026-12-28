module

public import Proofs.BeeKEM.Security.CommonIntervalWidth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value)

variable {m q k d : Nat} {t : Transcript (User m)} {use : Access m}
  {a b : Coord m q} {s : Finset (Coord m q)} {w : Finset (Slot q)}

theorem Needs.touched (dep : Needs t a b) (ne : a ≠ b) :
    a ∈ Pins.touched q t.log ∧ b ∈ Pins.touched q t.log := by
  cases a with
  | inl => exact (ne (needs_user.mp dep)).elim
  | inr i =>
    cases b with
    | inl x =>
      obtain ⟨j, path, ⟨_, up, _, entered, _⟩, _⟩ := needs_initial.mp dep
      refine ⟨?_, entered_mem entered⟩
      rcases path.cases_head with rfl | ⟨_, edge, _⟩
      · exact row_mem up
      · obtain ⟨_, _, sent, _⟩ := edge
        exact row_mem sent
    | inr j =>
      have path := needs_row.mp dep
      constructor
      · rcases path.cases_head with eq | ⟨_, edge, _⟩
        · exact (ne (congrArg Sum.inr eq)).elim
        · obtain ⟨_, _, sent, _⟩ := edge
          exact row_mem sent
      · rcases path.cases_tail with eq | ⟨_, _, edge⟩
        · exact (ne (congrArg Sum.inr eq.symm)).elim
        · obtain ⟨_, _, _, _, _, sent, _⟩ := edge
          exact row_mem sent

theorem Independent.with_unused (free : Independent use k t s)
    (pass : clear q use k t = true) : Independent use k t (s ∪ (touched q t.log)ᶜ) := by
  constructor
  · apply Finset.union_subset free.1
    intro c absent
    exact (least_independent pass).1 (Finset.mem_compl.mpr fun used ↦
      Finset.mem_compl.mp absent (positions_subset pass used))
  · intro x hx y hy ne dep
    obtain ⟨left, right⟩ := Needs.touched dep ne
    have xmem := (Finset.mem_union.mp hx).resolve_right
      (fun h ↦ Finset.mem_compl.mp h left)
    have ymem := (Finset.mem_union.mp hy).resolve_right
      (fun h ↦ Finset.mem_compl.mp h right)
    exact ne (free.2.eq xmem ymem dep)

theorem Independent.discount (free : Independent use k t s)
    (pass : clear q use k t = true) (sub : s ⊆ touched q t.log) :
    requiredBits q use k t + s.card ≤ (touched q t.log).card := by
  have disjoint : Disjoint s (touched q t.log)ᶜ :=
    Finset.disjoint_left.mpr fun _ h h' ↦ Finset.mem_compl.mp h' (sub h)
  have le := (free.with_unused pass).bound
  rw [Finset.card_union_of_disjoint disjoint] at le
  have total := card_total (touched q t.log)
  have small := Finset.card_le_card sub
  unfold requiredBits
  omega

def Parallel (g : DAG) (w : Finset (Slot q)) : Prop :=
  ∀ i ∈ w, ∀ j ∈ w, i ≠ j → Concurrent g (i.val+1) (j.val+1)

theorem parallel_independent (pair : Parallel t.dag w)
    (off : ∀ i ∈ w, (least q use t).row i = false)
    (on : ∀ i ∈ w, Scan.walletClear t.dag t.log k i = true) :
    Independent use k t (w.image Sum.inr) := by
  constructor
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact mem_optional.mpr ⟨off i hi, on i hi⟩
  · intro a ha b hb ne dep
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have diff : i ≠ j := fun eq ↦ ne (congrArg Sum.inr eq)
    exact (pair i hi j hj diff).2.2 (Needs.past dep diff)

theorem parallel_discount (pass : clear q use k t = true) (pair : Parallel t.dag w)
    (published : ∀ i ∈ w, IsUpdate t.log (i.val+1))
    (off : ∀ i ∈ w, (least q use t).row i = false)
    (on : ∀ i ∈ w, Scan.walletClear t.dag t.log k i = true) :
    requiredBits q use k t + w.card ≤ (touched q t.log).card := by
  have active : w.image Sum.inr ⊆ touched q t.log := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_, sent⟩ := published i hi
    exact row_mem sent
  have bound := (parallel_independent pair off on).discount pass active
  rw [Finset.card_image_of_injective _ Sum.inr_injective] at bound
  exact bound

theorem parallel_after (pass : clear q use k t = true) (pair : Parallel t.dag w)
    (published : ∀ i ∈ w, IsUpdate t.log (i.val+1))
    (outside : ∀ i ∈ w, ∀ j : Slot q, Targets use t.log j →
      i.val+1 ∉ t.dag.atEvent (j.val+1))
    (on : ∀ i ∈ w, Scan.walletClear t.dag t.log k i = true) :
    requiredBits q use k t + w.card ≤ (touched q t.log).card := by
  apply parallel_discount pass pair published _ on
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨j, hit, path⟩ := least_row.mp yes
  exact outside i hi j hit path.in_view

theorem not_scarce_of_parallel (pass : clear q use k t = true) (pair : Parallel t.dag w)
    (published : ∀ i ∈ w, IsUpdate t.log (i.val+1))
    (outside : ∀ i ∈ w, ∀ j : Slot q, Targets use t.log j →
      i.val+1 ∉ t.dag.atEvent (j.val+1))
    (on : ∀ i ∈ w, Scan.walletClear t.dag t.log k i = true)
    (few : (touched q t.log).card ≤ d + w.card) :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t (2^d) :=
  not_scarce_of_width pass
    (Nat.le_of_add_le_add_right ((parallel_after pass pair published outside on).trans few))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
