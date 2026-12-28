module

public import Proofs.BeeKEM.Security.CommonIntervalFactor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord value)

variable {m q k a : Nat} {t : Transcript (User m)} {use : Access m}
  {s : Finset (Coord m q)} {ι : Type} {parts : Finset ι} {block : ι → Finset (Coord m q)}
  {group : ι → Finset (Slot q)}

theorem choices_lower (t : Transcript (User m)) (s : Finset (Coord m q)) :
    s.card+1 ≤ (choices t s).card := by
  let single : Coord m q → Finset (Coord m q) := fun c ↦ {c}
  have inj : Function.Injective single := by
    intro c d eq
    simpa [single] using eq
  have absent : ∅ ∉ s.image single := by simp [single]
  have sub : insert ∅ (s.image single) ⊆ choices t s := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | mem
    · exact mem_choices.mpr ⟨Finset.empty_subset _, by simp⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp mem
      exact mem_choices.mpr ⟨Finset.singleton_subset_iff.mpr hc,
        by simp [single]⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent, Finset.card_image_of_injective _ inj] at bound
  exact bound

theorem choices_product
    (sep : ∀ i ∈ parts, ∀ j ∈ parts, i ≠ j → Separated t (block i) (block j)) :
    (choices t (parts.biUnion block)).card = ∏ i ∈ parts, (choices t (block i)).card := by
  classical
  induction parts using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.prod_empty, choices_antichain]
    · simp
    · rw [Finset.coe_empty]
      exact IsAntichain.empty
  | @insert i parts missing ih =>
    have apart : Separated t (block i) (parts.biUnion block) := by
      intro x hx y hy
      obtain ⟨j, hj, inside⟩ := Finset.mem_biUnion.mp hy
      exact sep i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun eq ↦ missing (eq.symm ▸ hj)) x hx y inside
    rw [Finset.biUnion_insert, Finset.prod_insert missing, apart.factor]
    exact congrArg _ (ih fun _ hj _ hk ↦ sep _ (Finset.mem_insert_of_mem hj) _
      (Finset.mem_insert_of_mem hk))

theorem choices_product_le
    (sep : ∀ i ∈ parts, ∀ j ∈ parts, i ≠ j → Separated t (block i) (block j))
    (active : ∀ i ∈ parts, block i ⊆ s) :
    (∏ i ∈ parts, ((block i).card+1)) ≤ (choices t s).card := by
  have sub : parts.biUnion block ⊆ s := by
    intro x hx
    obtain ⟨j, hj, mem⟩ := Finset.mem_biUnion.mp hx
    exact active j hj mem
  refine le_trans ?_ (Finset.card_le_card (choices_mono (t := t) sub))
  rw [choices_product sep]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ choices_lower _ _)

theorem concurrent_separated {r w : Finset (Slot q)}
    (pair : ∀ i ∈ r, ∀ j ∈ w, Concurrent t.dag (i.val+1) (j.val+1)) :
    Separated t (r.image Sum.inr) (w.image Sum.inr) := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨diff, left, right⟩ := pair i hi j hj
  have ne : i ≠ j := fun eq ↦ diff (congrArg (fun u : Slot q ↦ u.val+1) eq)
  exact ⟨fun dep ↦ right (dep.past ne), fun dep ↦ left (dep.past ne.symm)⟩

theorem local_product
    (pair : ∀ b ∈ parts, ∀ c ∈ parts, b ≠ c →
      ∀ i ∈ group b, ∀ j ∈ group c, Concurrent t.dag (i.val+1) (j.val+1))
    (issued : ∀ b ∈ parts, ∀ i ∈ group b, IsUpdate t.log (i.val+1))
    (off : ∀ b ∈ parts, ∀ i ∈ group b, (least q use t).row i = false)
    (on : ∀ b ∈ parts, ∀ i ∈ group b, Scan.walletClear t.dag t.log k i = true) :
    (∏ b ∈ parts, ((group b).card+1)) ≤ (localChoices q use k t).card := by
  let rows := fun b ↦ (group b).image (Sum.inr : Slot q → Coord m q)
  have active : ∀ b ∈ parts, rows b ⊆ optional q use k t ∩ touched q t.log := by
    intro b hb c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_, ev⟩ := issued b hb i hi
    exact Finset.mem_inter.mpr ⟨mem_optional.mpr ⟨off b hb i hi, on b hb i hi⟩, row_mem ev⟩
  have sep : ∀ b ∈ parts, ∀ c ∈ parts, b ≠ c → Separated t (rows b) (rows c) :=
    fun b hb c hc ne ↦ concurrent_separated (pair b hb c hc ne)
  simpa only [rows, Finset.card_image_of_injective _ Sum.inr_injective, localChoices] using
    choices_product_le sep active

theorem not_scarce_of_branches (pass : clear q use k t = true)
    (pair : ∀ b ∈ parts, ∀ c ∈ parts, b ≠ c →
      ∀ i ∈ group b, ∀ j ∈ group c, Concurrent t.dag (i.val+1) (j.val+1))
    (issued : ∀ b ∈ parts, ∀ i ∈ group b, IsUpdate t.log (i.val+1))
    (outside : ∀ b ∈ parts, ∀ i ∈ group b, ∀ j : Slot q,
      Targets use t.log j → i.val+1 ∉ t.dag.atEvent (j.val+1))
    (on : ∀ b ∈ parts, ∀ i ∈ group b, Scan.walletClear t.dag t.log k i = true)
    (enough : 2^(touched q t.log).card ≤ a * ∏ b ∈ parts, ((group b).card+1)) :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t a := by
  have off : ∀ b ∈ parts, ∀ i ∈ group b, (least q use t).row i = false := by
    intro b hb i hi
    apply Bool.eq_false_iff.mpr
    intro mark
    obtain ⟨j, hit, path⟩ := least_row.mp mark
    exact outside b hb i hi j hit path.in_view
  exact not_scarce_iff_local.mpr ⟨pass,
    enough.trans (Nat.mul_le_mul_left _ (local_product pair issued off on))⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
