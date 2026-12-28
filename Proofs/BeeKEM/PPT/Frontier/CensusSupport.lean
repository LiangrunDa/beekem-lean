module

public import Proofs.BeeKEM.PPT.Frontier.CensusLine

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census.Board

open Live Finset Classical

variable {U : Type} {P : Suite} {n r v : Nat} [DecidableEq U] (B : Board U P n)
    (A : Voters U P n r) (D : Voters U P n v)

theorem freq_le (b : Bool) (L : Finset (Line U)) : ∑ l ∈ L, B.freq A b l ≤ 1 := by
  simp only [freq,← sum_div,← Nat.cast_sum]
  refine div_le_one_of_le₀ (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  let X (i : Fin r) := (B.route b (none,∅) 0 (A i)).1
  calc
    _ ≤ ∑ l ∈ L, (univ.filter fun i ↦ X i = l).card := by
      unfold votes Paths.count
      refine sum_le_sum fun l _ ↦ card_le_card ?_
      intro i hi
      have eq := (B.route_iff b (none,∅) 0 (A i) l true).mpr (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst eq⟩
    _ ≤ r := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_filter_le ..).trans_eq (card_fin _)

private theorem script_length (b : Bool) (s : Public.State U P) (j : Nat) (l : Line U) :
    (B.script b s j l).length = l.length := by
  induction l generalizing s j with
  | nil => rfl
  | cons r l ih => simp only [script,List.length_cons,ih]

theorem scripts_length {q : Nat} (lim : ∀ a, (A a).Within q) {l : Line U}
    (mem : l ∈ B.scripts A) : l.length ≤ q := by
  obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp mem
  let p := B.route b (none,∅) 0 (A i)
  have follows := (B.route_iff b (none,∅) 0 (A i) p.1 p.2).mp rfl
  exact (B.script_length b (none,∅) 0 p.1).symm.trans_le (Paths.length (lim i) follows)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census.Board
