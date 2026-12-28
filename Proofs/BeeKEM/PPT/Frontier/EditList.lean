module

public import Proofs.BeeKEM.PPT.Frontier.EditBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Edits

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Neighborhood (Coord radix)
open Replay.Nearby (active mem_active)

variable {M Q h d : Nat}

private def index (a : Coord M Q) : Nat := (finSumFinEquiv a).val

private theorem index_inj : Function.Injective (index (M := M) (Q := Q)) :=
  Fin.val_injective.comp finSumFinEquiv.injective

private theorem index_lt (a : Coord M Q) : index a < radix M Q :=
  Nat.lt_succ_of_lt (finSumFinEquiv a).isLt

private def digits (M Q h c : Nat) : Nat → Finset Nat
  | 0 => ∅
  | d+1 => insert (c % radix M Q) (digits M Q h (c / alphabet M Q h) d)

private theorem digits_card (M Q h c d : Nat) : (digits M Q h c d).card ≤ d := by
  induction d generalizing c with
  | zero => simp [digits]
  | succ d ih =>
    rw [digits]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (ih _))

private theorem hit {c x : Nat} (pos : 0 < lookup M Q h c x d) :
    x ∈ digits M Q h c d := by
  induction d generalizing c with
  | zero => simp [lookup] at pos
  | succ d ih =>
    rw [lookup] at pos
    rw [digits, Finset.mem_insert]
    split at pos
    · exact Or.inl (Eq.symm ‹_›)
    · exact Or.inr (ih pos)

theorem active_sheet (h d : Nat) (i : Wide.Slot Q) (c : Fin (width M Q h d)) :
    (active i (sheet h d i c)).card ≤ d := by
  refine le_trans ?_ (digits_card M Q h c.val d)
  refine Finset.card_le_card_of_injOn index ?_ index_inj.injOn
  intro a ha
  obtain ⟨ne,yes⟩ := mem_active.mp ha
  apply hit
  cases a with
  | inl u => exact of_decide_eq_true yes
  | inr j =>
    have neq : j.val ≠ i.val := fun eq ↦ ne (congrArg Sum.inr (Fin.ext eq))
    change decide (0 < row M Q h d c.val i.val j.val) = true at yes
    rw [row, ite_eq_right neq] at yes
    exact of_decide_eq_true yes

private theorem lookup_zero (M Q h x d : Nat) : lookup M Q h 0 x d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [lookup,ih]

private theorem pack_lt {a b r s : Nat} (ha : a < r) (hb : b < s) :
    a + r * b < r * s := by
  calc
    _ < r + r * b := Nat.add_lt_add_right ha _
    _ = r * (b+1) := by rw [Nat.mul_succ,Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hb

private theorem write (f : Coord M Q → Nat) (cap : ∀ a, f a ≤ h)
    (s : Finset (Coord M Q)) (few : s.card ≤ d) :
    ∃ c : Fin (width M Q h d), ∀ a : Coord M Q,
      lookup M Q h c.val (index a) d = if a ∈ s then f a else 0 := by
  induction d generalizing s with
  | zero =>
    have empty : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero few)
    exact ⟨⟨0,positive ..⟩,fun a ↦ by simp [empty,lookup]⟩
  | succ d ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · exact ⟨⟨0,positive ..⟩,fun x ↦ by simp [lookup_zero]⟩
    obtain ⟨c, code⟩ := ih (s.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
    have small : f a < h+1 := Nat.lt_succ_of_le (cap a)
    let v := f a + (h+1)*c.val
    let u := index a + radix M Q * v
    have bound : u < width M Q h (d+1) := by
      rw [width,pow_succ',alphabet,Nat.mul_assoc]
      exact pack_lt (index_lt a) (pack_lt small c.isLt)
    have head : u % radix M Q = index a :=
      (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt (index_lt a))
    have rem : u / radix M Q = v := by
      unfold u
      rw [Nat.add_mul_div_left _ _ (show 0 < radix M Q from Nat.succ_pos _),
        Nat.div_eq_of_lt (index_lt a),Nat.zero_add]
    have val : v % (h+1) = f a :=
      (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt small)
    have tail : u / alphabet M Q h = c.val := by
      rw [alphabet,← Nat.div_div_eq_div_mul,rem]
      unfold v
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt small,Nat.zero_add]
    refine ⟨⟨u,bound⟩,fun x ↦ ?_⟩
    change lookup M Q h u (index x) (d+1) = _
    rw [lookup,head,rem,val,tail,code]
    by_cases eq : a = x
    · subst x
      simp [ha]
    · simp [index_inj.eq_iff,eq,Ne.symm eq]

theorem realize (hh : 0 < h) (i : Wide.Slot Q) (F : Profile M Q)
    (high : F.keep i = h) (cap : ∀ j, F.keep j ≤ h) (few : (active i F).card ≤ d) :
    ∃ c : Fin (width M Q h d), sheet h d i c = F := by
  let f : Coord M Q → Nat := Sum.elim (fun u ↦ if F.initial u then 1 else 0) F.keep
  have lim : ∀ a, f a ≤ h := by
    rintro (u|j)
    · change (if F.initial u then 1 else 0) ≤ h
      split <;> omega
    · exact cap j
  obtain ⟨c,code⟩ := write f lim _ few
  refine ⟨c, congrArg₂ Profile.mk ?_ ?_⟩
  · funext u
    change decide (0 < lookup M Q h c.val (index (Q := Q) (.inl u)) d) = F.initial u
    rw [code]
    cases hu : F.initial u <;> simp [mem_active,Neighborhood.value,Profile.leaves,f,hu]
  · funext j
    by_cases eq : j = i
    · subst j
      exact (deep h d i c).trans high.symm
    have neq : j.val ≠ i.val := fun val ↦ eq (Fin.ext val)
    change row M Q h d c.val i.val j.val = F.keep j
    rw [row,ite_eq_right neq]
    change lookup M Q h c.val (index (M := M) (.inr j)) d = F.keep j
    rw [code]
    simp [mem_active,Neighborhood.value,Profile.leaves,f,eq]
    omega

theorem list_iff (hh : 0 < h) (k d : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) :
    (∃ c : Fin (width M Q h d), (Evidence.byLog Q h k t).Valid (sheet h d i c)) ↔
      easy hh k d i t := by
  constructor
  · rintro ⟨c,v⟩
    have high := (deep h d i c).ge
    have sub := (TracePlan.least_required hh v high).leaves
    exact ⟨TracePlan.full_of_valid v high, (Finset.card_le_card
      (Replay.Nearby.active_mono sub)).trans (active_sheet h d i c)⟩
  · rintro ⟨top,few⟩
    obtain ⟨ready,free⟩ := (TracePlan.full_iff hh).mp top
    obtain ⟨c,eq⟩ := realize hh i _ (TracePlan.required_deep hh i t)
      (TracePlan.required_cap hh i t) few
    refine ⟨c,?_⟩
    rw [eq]
    exact TracePlan.transfer (TracePlan.required_valid hh ready) free

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Edits
