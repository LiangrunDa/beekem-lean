module

public import Proofs.BeeKEM.Security.SelectLevelsCertificate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Evidence

variable {C : Set (Evidence m q h)}

theorem gather_allows {M : Profile m q} {j : Slot q} {d : Nat}
    (all : ∀ E ∈ C, E.Allows j M d) (bound : d ≤ h) : (gather C).Allows j M d := by
  classical
  refine ⟨fun pos ↦ decide_eq_true fun E mem ↦ (all E mem).1 pos,?_⟩
  intro l ps found active s hs
  have low : l < h-1 := by omega
  obtain rfl := Option.some.inj (found.symm.trans (gather_get j low))
  obtain ⟨E,mem,xs,get,inList⟩ := mem_demands.mp (Finset.mem_toList.mp hs)
  exact (all E mem).2 l xs get active s inList

private theorem detect (ne : C.Nonempty) (p : Evidence m q h → Prop) :
    ∃ E ∈ C, p E → ∀ F ∈ C, p F := by
  by_cases all : ∀ F ∈ C, p F
  · obtain ⟨E,mem⟩ := ne
    exact ⟨E,mem,fun _ ↦ all⟩
  push Not at all
  obtain ⟨E,mem,fail⟩ := all
  exact ⟨E,mem,fun hit ↦ (fail hit).elim⟩

theorem finite_witness (ne : C.Nonempty) (i : Slot q) :
    ∃ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C ∧
      W.card ≤ (m+1) + (i.val+1) ∧
      ∀ M, (∀ E ∈ W, E.Valid M) → Stronger h (i.val+1) (gather C).optimal M := by
  classical
  let N := (gather C).optimal
  choose leaf memLeaf leafOk using fun x ↦ detect ne (fun E ↦ E.initial x = true)
  choose row memRow rowOk using fun a : Fin (i.val+1) ↦
    let j := Fin.castLE i.isLt a
    detect ne (fun E ↦ E.Allows j N (N.keep j+1))
  let pick : User m ⊕ Fin (i.val+1) → Evidence m q h := Sum.elim leaf row
  let W := Finset.univ.image pick
  refine ⟨W,?_,?_,?_⟩
  · intro E mem
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
    exact Sum.rec (fun a ↦ memLeaf a) (fun a ↦ memRow a) x
  · simpa only [Finset.card_univ, Fintype.card_sum, User, Fintype.card_fin] using
      (Finset.card_image_le (f := pick) (s := Finset.univ))
  intro M valid
  have initial (x : User m) (yes : M.initial x = true) : N.initial x = true := by
    rw [show N.initial = (gather C).initial from initial_eq _]
    exact decide_eq_true (leafOk x ((valid _ (Finset.mem_image.mpr
      ⟨Sum.inl x,Finset.mem_univ _,rfl⟩)).1 x yes))
  refine ⟨initial,?_⟩
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro past
    by_contra! tooHigh
    let a : Fin (i.val+1) := ⟨j.val,past⟩
    have one : (row a).Allows j M (M.keep j) :=
      (valid _ (Finset.mem_image.mpr ⟨Sum.inr a, Finset.mem_univ _, rfl⟩)).2 j
    have earlier : Stronger h j.val N M :=
      ⟨initial,fun b lt ↦ ih b lt (lt.trans past)⟩
    have next := one.mono (l := N.keep j+1) (lt_min_iff.mp tooHigh).1 earlier le_rfl
    have all : ∀ E ∈ C, E.Allows j N (N.keep j+1) := rowOk a next
    have bound : N.keep j+1 ≤ h := (lt_min_iff.mp tooHigh).2
    have enough := le_limit (gather_allows all bound) bound
    exact (Nat.not_succ_le_self (N.keep j)) (enough.trans_eq ((gather C).optimal_eq j).symm)

def Joint (C : Set (Evidence m q h)) (i : Slot q) : Prop :=
  ∃ M : Profile m q, h ≤ M.keep i ∧ ∀ E ∈ C, E.Valid M

theorem joint_iff (i : Slot q) :
    Joint C i ↔ ∀ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C →
      W.card ≤ (m+1) + (i.val+1) → Joint (↑W : Set (Evidence m q h)) i := by
  constructor
  · rintro ⟨M,deep,ok⟩ W sub _
    exact ⟨M,deep,fun E mem ↦ ok E (sub mem)⟩
  intro small
  by_cases ne : C.Nonempty
  · obtain ⟨W,sub,card,top⟩ := finite_witness ne i
    obtain ⟨M,deep,ok⟩ := small W sub card
    have high := (top M ok).2 i (Nat.lt_succ_self _)
    rw [min_eq_right deep] at high
    exact ⟨_,high,(gather_valid (gather C).optimal_le).mp (gather C).optimal_valid⟩
  exact ⟨⟨fun _ ↦ false,fun _ ↦ h⟩,le_rfl,fun E mem ↦ (ne ⟨E,mem⟩).elim⟩

end Evidence

namespace Groups

variable {L : Nat} (part : Partition m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

theorem compatible_finite :
    Compatible part hh K e f k A i S ↔
    ∀ r (W : Finset (Evidence m q h)), (↑W : Set (Evidence m q h)) ⊆ reached part hh K e f k A i S r →
      W.card ≤ (m+1) + (i.val+1) → Evidence.Joint (↑W : Set (Evidence m q h)) i := by
  unfold Compatible
  refine forall_congr' fun r ↦ ?_
  rw [← Evidence.joint_iff, ← Evidence.common_inputs hh (row_allowed part hh K e f k A i S r),
    Evidence.common_iff hh]
  rfl

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
