module

public import Proofs.BeeKEM.Security.SelectLevelsFirstKeyBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

section Order

variable {X : Type} [DecidableEq X] (b : Nat) (ks xs : List X) {x : X}

def known (b : Nat) (ks : List X) := (ks.eraseDups.take b).toFinset

theorem card_order : ks.eraseDups.length = ks.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_eraseDups (l := ks))]
  exact congrArg Finset.card (by ext; simp)

theorem known_full (le : ks.toFinset.card ≤ b) : known b ks = ks.toFinset := by
  rw [known,List.take_of_length_le ((card_order ks).trans_le le)]
  ext
  simp

theorem stable (seen : x ∈ ks) : x ∈ known b (ks ++ xs) ↔ x ∈ known b ks := by
  unfold known
  rw [List.eraseDups_append]
  by_cases le : b ≤ ks.eraseDups.length
  · rw [List.take_append_of_le_length le]
  have sub : ks.eraseDups <+: (ks.eraseDups ++ (xs.removeAll ks).eraseDups).take b := by
    have eq := (List.prefix_append ks.eraseDups (xs.removeAll ks).eraseDups).take b
    rwa [List.take_of_length_le (le_of_not_ge le)] at eq
  have mem := List.mem_eraseDups.mpr seen
  rw [List.take_of_length_le (le_of_not_ge le)]
  exact iff_of_true (List.mem_toFinset.mpr (sub.subset mem)) (List.mem_toFinset.mpr mem)

theorem known_mono : known b ks ⊆ known (b+1) ks := by
  intro x hx
  simp only [known,List.mem_toFinset,List.take_add_one,List.mem_append] at hx ⊢
  exact .inl hx

theorem new_iff :
    x ∈ known (b+1) ks ∧ x ∉ known b ks ↔ ks.eraseDups[b]? = some x := by
  simp only [known,List.mem_toFinset,List.take_add_one,List.mem_append]
  cases eq : ks.eraseDups[b]? with
  | none => simp
  | some y =>
    have nd : (ks.eraseDups.take (b+1)).Nodup := List.nodup_eraseDups.take
    rw [List.take_add_one,eq] at nd
    have fresh : y ∉ ks.eraseDups.take b := by
      exact (List.nodup_cons.mp (List.nodup_append_comm.mp nd)).1
    by_cases same : x = y
    · subst x; simp [fresh]
    simp [same,Ne.symm same]

theorem new_stays (fresh : x ∈ known (b+1) ks ∧ x ∉ known b ks) :
    (ks ++ xs).eraseDups[b]? = some x := by
  have seen : x ∈ ks :=
    List.mem_eraseDups.mp (List.mem_of_mem_take (List.mem_toFinset.mp fresh.1))
  rw [← new_iff,stable _ _ _ seen,stable _ _ _ seen]
  exact fresh

end Order

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.FirstKey
