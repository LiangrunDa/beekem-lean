module

public import Proofs.BeeKEMVariants.D1.Transport.HeadTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U Sig : Type} {g : History U} {s : View} {b : Frame U} {w : Finset U}

def refs (j : ℕ) (rs : List Link) : ℕ :=
  rs.countP fun r ↦ decide (r = .real j)

def archived (j : ℕ) : Archive U Sig → ℕ
  | [] => 0
  | p :: ps => refs j p.body + archived j ps

def weight (j : ℕ) (b : Frame U) : ℕ :=
  (b.keys.filter fun x ↦ b.slot x = j).card + refs j b.z

def volume (j : ℕ) (q : State U Sig) : ℕ := weight j q.top + archived j q.files

variable [LinearOrder U]

theorem rows (b : Frame U) (w : Finset U) (j : ℕ) :
    refs j (b.rows w) = (w.filter fun x ↦ b.slot x = j).card := by
  have eq := (Finset.sort_nodup w (· ≤ ·)).card_eq_countP (P := fun x ↦ b.slot x = j)
  rw [Finset.sort_toFinset] at eq
  simp only [refs, Frame.rows, List.countP_map, Function.comp_def, Link.real.injEq]
  exact eq.symm

theorem shift (sub : w ⊆ b.keys) (j : ℕ) : weight j (b.shift w) = weight j b := by
  have inside : (w.filter fun x ↦ b.slot x = j) ⊆
      (b.keys.filter fun x ↦ b.slot x = j) := Finset.filter_subset_filter _ sub
  have eq : ((b.keys \ w).filter fun x ↦ b.slot x = j) =
      (b.keys.filter fun x ↦ b.slot x = j) \ (w.filter fun x ↦ b.slot x = j) := by
    ext x
    simp
    tauto
  have moved : refs j (b.z ++ b.rows w) =
      refs j b.z + (w.filter fun x ↦ b.slot x = j).card := by
    rw [← rows b w j]
    exact List.countP_append
  simp only [weight, Frame.shift, moved]
  erw [eq]
  have count := Finset.card_sdiff_add_card_eq_card inside
  omega

theorem basis (g : History U) (s : View) (i j : ℕ) (b : Frame U) :
    weight j (b.basis g s i) ≤ weight j b := by
  unfold Frame.basis
  split
  · change 0 ≤ _
    exact Nat.zero_le _
  · exact (shift (Frame.lost_sub ..) _).le

theorem add (g : History U) (s : View) (i j : ℕ) (b : Frame U) :
    weight j (b.add g s i) ≤ weight j b + if i = j then 1 else 0 := by
  let a := (g.event i).author
  let old := b.keys.filter fun x ↦ b.slot x = j
  let now := (insert a b.keys).filter fun x ↦ Function.update b.slot a i x = j
  have subset : now ⊆ (if i = j then insert a old else old) := by
    intro x hx
    obtain ⟨hm, hit⟩ := Finset.mem_filter.mp hx
    by_cases who : x = a
    · subst x
      rw [Function.update_self] at hit
      rw [ite_eq_left hit]
      exact Finset.mem_insert_self ..
    · rw [Function.update_of_ne who] at hit
      have prior : x ∈ old := Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hm).resolve_left who, hit⟩
      split
      · exact Finset.mem_insert_of_mem prior
      · exact prior
  unfold Frame.add
  dsimp only
  split
  · change now.card + refs j b.z ≤ old.card + refs j b.z + _
    have bound := Finset.card_le_card subset
    split
    · rename_i eq
      rw [ite_eq_left eq] at bound
      have le := Finset.card_insert_le a old
      omega
    · rename_i ne
      rw [ite_eq_right ne] at bound
      omega
  · by_cases eq : i = j <;> simp [weight, refs, eq, Nat.add_assoc]

omit [LinearOrder U] in
theorem compact (sign : Sign U Sig) (y : U) (j : ℕ) (q : State U Sig) :
    volume j (q.compact sign y) = volume j q := by
  unfold State.compact
  split
  · rfl
  · simp [volume, weight, archived, signBody, refs, Nat.add_assoc]

theorem next (sign : Sign U Sig) (y : U) (g : History U) (s : View)
    (i j : ℕ) (q : State U Sig) :
    volume j (q.next sign y g s i) ≤ volume j q + if i = j then 1 else 0 := by
  rw [State.next, compact, volume, volume]
  simp only [State.prepare]
  have first := basis g s i j q.top
  have last := add g (joined g s i) i j (q.top.basis g s i)
  omega

end Proofs.BeeKEM.Variants.C1.Head.Fan
