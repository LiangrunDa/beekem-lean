module

public import Proofs.BeeKEM.Security.CommonIntervalInverse

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Binary

abbrev Assignment (α : Type) := α → Bool
open Finset

variable {α β : Type}
    {F H : Finset (Assignment α)} {i j : α} {b c : Bool} {x v : Assignment α}

def PairwiseTest (F : Finset (Assignment α)) : Prop :=
  ∀ v ∉ F, F.Nonempty → ∃ i j, ∀ x ∈ F, x i = v i → x j ≠ v j

def ByBit (f : Assignment α → Assignment β) : Prop :=
  ∀ j, ∃ i, ∀ x y, x i = y i → f x j = f y j

theorem PairwiseTest.pull {G : Finset (Assignment β)} (test : PairwiseTest G)
    {f : Assignment α → Assignment β} (single : ByBit f)
    (matchF : ∀ x, x ∈ F ↔ f x ∈ G) : PairwiseTest F := by
  rintro v bad ⟨y, hy⟩
  obtain ⟨i, j, block⟩ := test (f v) (mt (matchF v).mpr bad) ⟨_, (matchF y).mp hy⟩
  obtain ⟨a, hi⟩ := single i
  obtain ⟨b, hj⟩ := single j
  exact ⟨a, b, fun x hx first last ↦ block _ ((matchF x).mp hx)
    (hi x v first) (hj x v last)⟩

theorem opposite {b c : Bool} (ne : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

def part (F : Finset (Assignment α)) (i : α) (b : Bool) := F.filter fun x ↦ x i = b

theorem mem_part : x ∈ part F i b ↔ x ∈ F ∧ x i = b := mem_filter

theorem part_sub : part F i b ⊆ F := filter_subset _ _

theorem part_split (F : Finset (Assignment α)) (i : α) (b : Bool) :
    (part F i b).card + (part F i (!b)).card = F.card := by
  have eq : (part F i (!b)) = F.filter fun x ↦ x i ≠ b := by
    ext x
    simp only [mem_part, mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun h eq ↦ (Bool.not_eq_self _).mp (h.symm.trans eq), opposite⟩
  rw [eq, part, card_filter_add_card_filter_not]

theorem PairwiseTest.part (test : PairwiseTest F) (i : α) (b : Bool) :
    PairwiseTest (Binary.part F i b) := by
  intro v bad live
  by_cases same : v i = b
  · obtain ⟨a, c, block⟩ := test v (fun mem ↦ bad (mem_part.mpr ⟨mem, same⟩)) (live.mono part_sub)
    exact ⟨a, c, fun _ hx ↦ block _ (part_sub hx)⟩
  exact ⟨i, i, fun _ hx eq ↦ False.elim (same (eq.symm.trans (mem_part.mp hx).2))⟩

variable [Fintype α]

def changing (F : Finset (Assignment α)) : Finset α :=
  univ.filter fun i ↦ ∃ x ∈ F, ∃ y ∈ F, x i ≠ y i

theorem changes : i ∈ changing F ↔ ∃ x ∈ F, ∃ y ∈ F, x i ≠ y i := by
  rw [changing, mem_filter, and_iff_right (mem_univ _)]

theorem changing_mono (sub : H ⊆ F) : changing H ⊆ changing F := by
  intro a ha
  obtain ⟨x, hx, y, hy, ne⟩ := changes.mp ha
  exact changes.mpr ⟨x, sub hx, y, sub hy, ne⟩

theorem fixed (ok : ∀ x ∈ F, x i = b) : i ∉ changing F := by
  intro active
  obtain ⟨x, hx, y, hy, ne⟩ := changes.mp active
  exact ne ((ok x hx).trans (ok y hy).symm)

theorem realizes (active : i ∈ changing F) (b : Bool) : ∃ x ∈ F, x i = b := by
  by_contra! none
  exact fixed (fun x hx ↦ opposite (none x hx)) active

def Compatible (F : Finset (Assignment α)) (v : Assignment α) : Prop :=
  ∀ i ∉ changing F, ∀ x ∈ F, x i = v i

theorem compatible (mem : v ∈ F) : Compatible F v :=
  fun _ stable _ hx ↦ of_not_not fun ne ↦ stable (changes.mpr ⟨_, hx, _, mem, ne⟩)

theorem Compatible.realizes (ok : Compatible F v) (existsF : F.Nonempty) (i : α) :
    ∃ x ∈ F, x i = v i := by
  by_cases active : i ∈ changing F
  · exact Binary.realizes active _
  obtain ⟨x, hx⟩ := existsF
  exact ⟨x, hx, ok _ active _ hx⟩

theorem Compatible.update [DecidableEq α] (ok : Compatible F v) (active : i ∈ changing F) (b : Bool) :
    Compatible F (Function.update v i b) :=
  fun j off x hx ↦ (ok _ off x hx).trans
    (Function.update_of_ne (fun (eq : j = i) ↦ off (eq.symm ▸ active)) b v).symm

def Implies (F : Finset (Assignment α)) (i : α) (b : Bool) (j : α) (c : Bool) : Prop :=
  ∀ x ∈ F, x i = b → x j = c

theorem PairwiseTest.block (test : PairwiseTest F) (live : F.Nonempty)
    (ok : Compatible F v) (bad : v ∉ F) :
    ∃ i j, i ≠ j ∧ i ∈ changing F ∧ j ∈ changing F ∧ Implies F i (v i) j (!v j) := by
  obtain ⟨i, j, block⟩ := test _ bad live
  obtain ⟨x, hx, first⟩ := ok.realizes live i
  obtain ⟨y, hy, last⟩ := ok.realizes live j
  exact ⟨i, j, fun eq ↦ block _ hx first (eq ▸ first),
    of_not_not fun off ↦ block _ hy (ok _ off y hy) last,
    of_not_not fun off ↦ block _ hx first (ok _ off x hx),
    fun z hz h ↦ opposite (block z hz h)⟩

theorem part_live (active : i ∈ changing F) (b : Bool) : (part F i b).Nonempty := by
  obtain ⟨y, hy⟩ := realizes active b
  exact ⟨y, mem_part.mpr hy⟩

theorem part_fixed (F : Finset (Assignment α)) (i : α) (b : Bool) : i ∉ changing (part F i b) :=
  fixed fun _ hx ↦ (mem_part.mp hx).2

theorem part_drop (active : i ∈ changing F) (b : Bool) :
    (changing (part F i b)).card + 1 ≤ (changing F).card :=
  card_lt_card ⟨changing_mono part_sub, fun back ↦ part_fixed _ _ _ (back active)⟩

theorem Implies.drop [DecidableEq α] (link : Implies F i b j c) (hi : i ∈ changing F)
    (hj : j ∈ changing F) (ne : i ≠ j) :
    (changing (part F i b)).card + 2 ≤ (changing F).card := by
  have off : j ∉ changing (part F i b) :=
    fixed fun x hx ↦ link x (mem_part.mp hx).1 (mem_part.mp hx).2
  have sub : changing (part F i b) ⊂ (changing F).erase i := by
    refine ⟨fun a ha ↦ mem_erase.mpr ⟨?_, changing_mono part_sub ha⟩,
      fun back ↦ off (back (mem_erase.mpr ⟨ne.symm, hj⟩))⟩
    exact fun eq ↦ part_fixed F i b (eq ▸ ha)
  have lt := card_lt_card sub
  rw [card_erase_of_mem hi] at lt
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Binary
