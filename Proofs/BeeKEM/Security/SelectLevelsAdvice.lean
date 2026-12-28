module

public import Proofs.BeeKEM.Security.SelectLevelsThrough

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Advice

variable {L : Nat} {i : Slot q}

def width (m h L : Nat) (i : Slot q) := L * (m+1 + (i.val+1)*h)

abbrev Entry (m h : Nat) (i : Slot q) := User m ⊕ Fin (i.val+1) × Fin h

def index (m h L : Nat) (i : Slot q) : (Fin L × Entry m h i) ≃ Fin (width m h L i) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)).trans finProdFinEquiv

def encode (h : Nat) (i : Slot q) (F : Fin L → Profile m q) : Bits (width m h L i) :=
  fun n ↦
    let v := (index m h L i).symm n
    match v.2 with
    | .inl u => (F v.1).initial u
    | .inr (a,l) => decide (l.val < (F v.1).keep (Fin.castLE i.isLt a))

def decode (m h L : Nat) (i : Slot q) (u : Bits (width m h L i)) (r : Fin L) : Profile m q where
  initial x := u (index m h L i (r,.inl x))
  keep j :=
    if e : j ≤ i then
      (Finset.univ.filter fun l : Fin h ↦
        u (index m h L i (r,.inr (⟨j.val,Nat.lt_succ_of_le e⟩,l)))).card
    else 0

theorem length (h d : Nat) :
    (Finset.univ.filter fun l : Fin h ↦ l.val < d).card = min d h := by
  rcases lt_or_ge d h with lt|ge
  · have eq : (Finset.univ.filter fun l : Fin h ↦ l.val < d) = Finset.Iio (⟨d,lt⟩ : Fin h) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [eq, Fin.card_Iio, min_eq_left lt.le]
  have eq : (Finset.univ.filter fun l : Fin h ↦ l.val < d) = Finset.univ := by
    ext l
    simp [l.isLt.trans_le ge]
  rw [eq,Finset.card_univ,Fintype.card_fin,min_eq_right ge]

theorem roundtrip (h : Nat) (i : Slot q) (F : Fin L → Profile m q) (r : Fin L) :
    decode m h L i (encode h i F) r = Evidence.trim h i (F r) := by
  simp only [decode,encode,Equiv.symm_apply_apply,decide_eq_true_eq,Evidence.trim]
  congr 1
  funext j
  split
  · exact length _ _
  · rfl

theorem width_le (m h L : Nat) (i : Slot q) :
    width m h L i ≤ L * (m+1 + (q+1)*h) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _)

theorem width_poly {m q h L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (i : ∀ z, Slot (q z)) :
    PolyBound (fun z ↦ width (m z) (h z) (L z) (i z)) := by
  obtain ⟨c,d,ok⟩ := pl.mul ((pm.add (PolyBound.const 1)).add ((pq.add (PolyBound.const 1)).mul ph))
  exact ⟨c,d,fun z hz ↦ (width_le _ _ _ _).trans (ok z hz)⟩

end Advice

namespace Groups

variable {L : Nat} (G : Groups m q L) (h : Nat) (i : Slot q)

def packed : Groups m q L where
  part := G.part
  profile := Advice.decode m h L i (Advice.encode h i G.profile)

theorem packed_eq (r : Fin L) : ((G.packed h i).profile r) = Evidence.trim h i (G.profile r) :=
  Advice.roundtrip _ _ _ _

variable {G h i} {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {S : Sources P Unit}

theorem Covers.packed (ok : G.Covers hh K e f k A i S) :
    (G.packed h i).Covers hh K e f k A i S := by
  constructor
  · intro r
    rw [packed_eq]
    simp [Evidence.trim,ok.1 r]
  refine ok.2.mono fun x good y hit ↦ ?_
  rw [packed_eq]
  exact (good y hit).trim i

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
