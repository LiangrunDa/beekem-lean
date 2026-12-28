module

public import Proofs.BeeKEM.Security.PhaseLearningColorBaseline
public import Proofs.BeeKEM.Security.PhaseLearningColorBank

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord size changes card_changes symbol unpack)

variable {m q p R : Nat}

def encodeList (R : Nat) (cs : List (Coord m q)) : Fin (size m q R) :=
  finFunctionFinEquiv (fun i : Fin R ↦ (symbol m q).symm cs[i.val]?)

theorem unpack_encodeList (cs : List (Coord m q)) (i : Fin R) :
    unpack m q R (encodeList R cs) i = cs[i.val]? := by
  simp only [unpack,encodeList,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

theorem decode_encodeList {cs : List (Coord m q)} (few : cs.length ≤ R) :
    changes m q R (encodeList R cs) = cs.toFinset := by
  ext c
  simp only [changes,Finset.mem_filter,Finset.mem_univ,true_and,unpack_encodeList,
    List.mem_toFinset,List.mem_iff_getElem?]
  constructor
  · exact fun ⟨i,eq⟩ ↦ ⟨i.val,eq⟩
  rintro ⟨i,eq⟩
  have lt : i < cs.length := (List.getElem?_eq_some_iff.mp eq).choose
  exact ⟨⟨i,lt.trans_le few⟩,eq⟩

namespace Palette

variable (R : Nat) (base : Site m q → Bool) (L : Limits m q)

def sparse : Palette m q (size m q R) where
  group a := encodeList R (a.errors base)
  label i := Limits.edit base (fun s ↦ decide (coor s ∈ changes m q R i))

theorem required_changes (i : Fin (size m q R)) (fits : L.Fits ((sparse R base).label i)) :
    (L.errors base).toFinset ⊆ changes m q R i := by
  intro c h
  have req := L.minimal base (mark := fun s ↦ decide (coor s ∈ changes m q R i))
    fits c (List.mem_toFinset.mp h)
  rwa [L.coor_site,decide_eq_true_eq] at req

theorem sparse_iff :
    (sparse R base).Fits L ↔ L.Sound ∧ (L.errors base).length ≤ R := by
  constructor
  · intro ok
    refine ⟨Limits.Fits.sound ok,?_⟩
    rw [← L.errors_card base]
    exact (Finset.card_le_card (required_changes R base L _ ok)).trans (card_changes _)
  rintro ⟨sound,few⟩
  unfold Fits sparse
  apply L.of_errors base sound
  intro c
  simp only [decode_encodeList few,L.coor_site,decide_eq_true_eq,List.mem_toFinset]

theorem sparse_optimal :
    (sparse R base).Fits L ↔ ∃ i, L.Fits ((sparse R base).label i) := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,?_⟩
  rintro ⟨i,ok⟩
  apply (sparse_iff R base L).mpr
  refine ⟨ok.sound,?_⟩
  rw [← L.errors_card base]
  exact (Finset.card_le_card (required_changes R base L i ok)).trans (card_changes _)

def near (pos : 0 < p) (bank : Fin p → Site m q → Bool) :
    Palette m q (p * size m q R) := join pos (sparse R ∘ bank)

theorem near_iff (pos : 0 < p) (bank : Fin p → Site m q → Bool) :
    (near R pos bank).Fits L ↔ L.Sound ∧ ∃ i, (L.errors (bank i)).length ≤ R := by
  simp only [near,join_iff,Function.comp_apply,sparse_iff,exists_and_left]

theorem near_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) :
    PolyBound (fun z ↦ p z * size (m z) (q z) R) := pp.mul (Neighborhood.poly pm pq R)

end Palette

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
