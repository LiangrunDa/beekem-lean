module

public import Proofs.BeeKEM.Security.SelectLevelsStrataSliceBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

def higher (J : Finset (Slot q)) (M : Profile m q) (d : Nat) :=
  J.filter fun j ↦ d < M.keep j

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))
    (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    {J : Finset (Slot q)} (off : Repeated.slot q c ∉ J)

local notation "D" => Tree.depth (v.net.materialize (v.net.dag.past c))
local notation "M" => plan q hh v c
local notation "i" => Repeated.slot q c

include ok mem sent off

theorem high_slice {r : Slot q} (hit : r ∈ higher J (M) d) :
    ∃ l : Fin h, l.val = d ∧
      focus (m := m) r l ∈ slice q hh v d (τ.key (D)) := by
  obtain ⟨old,sel⟩ := mem_filter.mp hit
  have lt : d < h := sel.trans_le (cap _)
  have ne : r ≠ i := fun eq ↦ off (eq ▸ old)
  exact ⟨⟨d,lt⟩,rfl,slice_root mem sent
    (marked_earlier ok mem sent (l := ⟨d,lt⟩) ne sel)⟩

include inj

theorem higher_empty (lt : (D) < d) : higher J (M) d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro r hit
  obtain ⟨l,_,found⟩ := high_slice ok mem sent off hit
  exact lt.not_ge (slice_le ok inj (issued_key mem sent le_rfl) found)

theorem higher_capacity (d : Nat) : (higher J (M) d).card + 1 ≤ 2^((D)-d) := by
  rcases le_or_gt d (D) with le|lt
  · let l : Fin h := ⟨d,le.trans_lt (ok.row c mem u τ sent).1⟩
    let F : Slot q → Address m q h := fun r ↦ focus r l
    have injF : Function.Injective F := by
      intro a b eq
      exact (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj eq))).1
    let T := higher J (M) d
    have count : (insert i T).card = T.card + 1 :=
      card_insert_of_notMem (fun hit ↦ off (mem_filter.mp hit).1)
    have sub : (insert i T).image F ⊆ slice q hh v d (τ.key (D)) := by
      intro a ha
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
      rcases mem_insert.mp hr with rfl | hit
      · have used : Reserved hh v c (focus i l) :=
          ⟨_,Ancestor.focus v.honest mem sent le,ok.path_place mem sent le⟩
        exact slice_root mem sent used
      obtain ⟨y,eq,found⟩ := high_slice ok mem sent off hit
      have same : y = l := Fin.ext eq
      rw [same] at found
      exact found
    have bound := card_le_card sub
    rw [card_image_of_injective _ injF,count] at bound
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^d by positivity)
    rw [← pow_add,Nat.sub_add_cancel le]
    exact (Nat.mul_le_mul_right _ bound).trans
      (slice_bound ok inj d (issued_key mem sent le_rfl))
  rw [higher_empty ok inj mem sent off lt,Nat.sub_eq_zero_of_le lt.le]
  simp

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
