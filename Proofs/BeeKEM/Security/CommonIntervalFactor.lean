module

public import Proofs.BeeKEM.Security.CommonIntervalDensity
public import Proofs.BeeKEM.Security.CommonIntervalConcurrent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord)

variable {m q k a : Nat} {t : Transcript (User m)} {use : Access m}
  {s r u v : Finset (Coord m q)}

def choices (t : Transcript (User m)) (s : Finset (Coord m q)) : Finset (Finset (Coord m q)) :=
  s.powerset.filter fun f ↦ ∀ i ∈ f, ∀ j ∈ f, Needs t i j → i = j

theorem mem_choices : u ∈ choices t s ↔ u ⊆ s ∧ IsAntichain (Needs t) (u : Set (Coord m q)) := by
  rw [choices, Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · exact fun h _ hi _ hj ne dep ↦ ne (h _ hi _ hj dep)
  · exact fun h _ hi _ hj dep ↦ h.eq hi hj dep

theorem choices_mono (sub : s ⊆ r) : choices t s ⊆ choices t r := by
  intro f hf
  obtain ⟨included, free⟩ := mem_choices.mp hf
  exact mem_choices.mpr ⟨included.trans sub, free⟩

theorem choices_antichain (free : IsAntichain (Needs t) (s : Set (Coord m q))) :
    (choices t s).card = 2^s.card := by
  have eq : choices t s = s.powerset := by
    ext f
    rw [mem_choices, Finset.mem_powerset]
    exact ⟨And.left, fun sub ↦ ⟨sub, free.subset (Finset.coe_subset.mpr sub)⟩⟩
  rw [eq, Finset.card_powerset]

def Separated (t : Transcript (User m)) (s r : Finset (Coord m q)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ r, ¬ Needs t u v ∧ ¬ Needs t v u

theorem Separated.disjoint (sep : Separated t s r) : Disjoint s r :=
  Finset.disjoint_left.mpr fun x hx hy ↦ (sep x hx x hy).1 (Needs.refl t x)

theorem Separated.join (sep : Separated t s r) (left : u ∈ choices t s)
    (right : v ∈ choices t r) : u ∪ v ∈ choices t (s ∪ r) := by
  obtain ⟨lu, first⟩ := mem_choices.mp left
  obtain ⟨rv, last⟩ := mem_choices.mp right
  refine mem_choices.mpr ⟨Finset.union_subset_union lu rv, ?_⟩
  intro x hx y hy ne dep
  rcases Finset.mem_union.mp hx with xin | xin <;>
    rcases Finset.mem_union.mp hy with yin | yin
  · exact ne (first.eq xin yin dep)
  · exact (sep x (lu xin) y (rv yin)).1 dep
  · exact (sep y (lu yin) x (rv xin)).2 dep
  · exact ne (last.eq xin yin dep)

theorem Separated.factor (sep : Separated t s r) :
    (choices t (s ∪ r)).card = (choices t s).card * (choices t r).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij' (fun f _ ↦ (f ∩ s, f ∩ r)) (fun z _ ↦ z.1 ∪ z.2)
  · intro f hf
    have free := (mem_choices.mp hf).2
    exact Finset.mem_product.mpr ⟨mem_choices.mpr ⟨Finset.inter_subset_right,
      free.subset (Finset.coe_subset.mpr Finset.inter_subset_left)⟩,
      mem_choices.mpr ⟨Finset.inter_subset_right,
      free.subset (Finset.coe_subset.mpr Finset.inter_subset_left)⟩⟩
  · intro z hz
    exact sep.join (Finset.mem_product.mp hz).1 (Finset.mem_product.mp hz).2
  · intro f hf
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (mem_choices.mp hf).1]
  · rintro ⟨u,v⟩ member
    obtain ⟨first, last⟩ := Finset.mem_product.mp member
    have left := (mem_choices.mp first).1
    have right := (mem_choices.mp last).1
    have none₁ : v ∩ s = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (sep.disjoint.symm.mono_left right)
    have none₂ : u ∩ r = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (sep.disjoint.mono_left left)
    simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr left,
      Finset.inter_eq_left.mpr right, none₁, none₂, Finset.union_empty, Finset.empty_union]

def localChoices (q : Nat) (use : Access m) (k : Nat) (t : Transcript (User m)) :=
  choices t (optional q use k t ∩ touched q t.log)

theorem factor_unused (pass : clear q use k t = true) :
    (antichains q use k t).card = (localChoices q use k t).card *
      2^((touched q t.log)ᶜ.card) := by
  let u := touched q t.log
  have unused : Independent use k t uᶜ := by
    have empty : Independent use k t (∅ : Finset (Coord m q)) :=
      ⟨Finset.empty_subset _, by rw [Finset.coe_empty]; exact IsAntichain.empty⟩
    simpa only [Finset.empty_union, u] using empty.with_unused pass
  have split : optional q use k t = (optional q use k t ∩ u) ∪ uᶜ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    by_cases h : c ∈ u
    · simp [h]
    · simp [h, unused.1 (Finset.mem_compl.mpr h)]
  have sep : Separated t (optional q use k t ∩ u) uᶜ := by
    intro b hb c hc
    have yes := (Finset.mem_inter.mp hb).2
    have no := Finset.mem_compl.mp hc
    have ne : b ≠ c := fun eq ↦ no (eq ▸ yes)
    exact ⟨fun dep ↦ no (dep.touched ne).2, fun dep ↦ no (dep.touched ne.symm).1⟩
  change (choices t (optional q use k t)).card = (choices t (optional q use k t ∩ u)).card *
    2^(uᶜ.card)
  calc
    _ = (choices t ((optional q use k t ∩ u) ∪ uᶜ)).card := congrArg (fun x ↦
      (choices t x).card) split
    _ = _ := by rw [sep.factor, choices_antichain unused.2]

theorem not_scarce_iff_local :
    ¬ Sample.scarce (Template.unrestricted m q).menu k use t a ↔
      clear q use k t = true ∧
        2^(touched q t.log).card ≤ a * (localChoices q use k t).card := by
  rw [not_scarce_iff]
  refine and_congr_right fun pass ↦ ?_
  rw [factor_unused pass, ← card_total (touched q t.log), pow_add, ← Nat.mul_assoc]
  exact ⟨fun h ↦ Nat.le_of_mul_le_mul_right h (by positivity),
    fun h ↦ Nat.mul_le_mul_right _ h⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
