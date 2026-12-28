module

public import Proofs.BeeKEM.Security.PhaseLearningColorBucket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

namespace Thin

variable {d R : Nat}

def ids (bits : Fin d → Bool) := (List.finRange d).filter bits

theorem mem_ids (bits : Fin d → Bool) (i : Fin d) :
    i ∈ ids bits ↔ bits i = true := by simp [ids]

def write (R : Nat) (xs : List (Fin d)) : Fin ((d+1)^R) :=
  finFunctionFinEquiv fun i : Fin R ↦ (finSuccEquiv d).symm xs[i.val]?

def unpack (key : Fin ((d+1)^R)) (i : Fin R) : Option (Fin d) :=
  finSuccEquiv d (finFunctionFinEquiv.symm key i)

def test (key : Fin ((d+1)^R)) (j : Fin d) :=
  (List.finRange R).any fun i ↦ decide (unpack key i = some j)

theorem test_iff (key : Fin ((d+1)^R)) (j : Fin d) :
    test key j = true ↔ ∃ i, unpack key i = some j := by
  simp [test]

theorem recover {bits : Fin d → Bool} (few : (ids bits).length ≤ R) :
    test (write R (ids bits)) = bits := by
  funext j
  rw [Bool.eq_iff_iff,test_iff,← mem_ids bits,List.mem_iff_getElem?]
  simp only [unpack,write,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  constructor
  · exact fun ⟨i,eq⟩ ↦ ⟨i.val,eq⟩
  rintro ⟨i,eq⟩
  have lt : i < (ids bits).length := (List.getElem?_eq_some_iff.mp eq).choose
  exact ⟨⟨i,lt.trans_le few⟩,eq⟩

theorem short {bits : Fin d → Bool} {key : Fin ((d+1)^R)}
    (ok : ∀ i, bits i = true → test key i = true) : (ids bits).length ≤ R := by
  have le : (ids bits).toFinset.card ≤ (Finset.univ.image (unpack key)).card := by
    apply Finset.card_le_card_of_injOn some _ (Option.some_injective _).injOn
    intro a ha
    obtain ⟨i,hi⟩ := (test_iff key a).mp (ok a ((mem_ids bits a).mp (List.mem_toFinset.mp ha)))
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have nd : (ids bits).Nodup := (List.nodup_finRange _).filter _
  rw [List.toFinset_card_of_nodup nd] at le
  exact le.trans (Finset.card_image_le.trans (by simp))

theorem poly {d : Nat → Nat} (pd : PolyBound d) (R : Nat) :
    PolyBound (fun z ↦ (d z + 1)^R) := by
  induction R with
  | zero => simpa only [pow_zero] using PolyBound.const 1
  | succ R ih => simpa only [pow_succ] using ih.mul (pd.add (PolyBound.const 1))

end Thin

namespace Buckets

variable {m q d p : Nat}
variable (D : Buckets m q d) (R : Nat) (L : Limits m q)

def thin : Palette m q ((d+1)^R) where
  group T := Thin.write R (Thin.ids (D.marked T))
  label i := Limits.edit D.base (D.read (Thin.test i))

theorem thin_required (i : Fin ((d+1)^R)) (fit : L.Fits ((D.thin R).label i)) :
    D.Separated L ∧ (Thin.ids (D.marked L)).length ≤ R := by
  refine ⟨D.separated_of_fit L (bits := Thin.test i) fit,Thin.short (key := i) ?_⟩
  intro j on
  obtain ⟨c,must,addr⟩ := (D.marked_iff L j).mp on
  have h := (L.edit_iff D.base (D.read (Thin.test i))).mp fit
  obtain ⟨y,same,yes⟩ := (D.read_iff _ _).mp ((h c).1 must)
  obtain rfl := Option.some.inj (same.symm.trans addr)
  exact yes

theorem thin_iff : (D.thin R).Fits L ↔
    D.Separated L ∧ (Thin.ids (D.marked L)).length ≤ R := by
  refine ⟨D.thin_required R L _,?_⟩
  rintro ⟨sep,few⟩
  have h := (D.palette_iff L).mpr sep
  simp only [Palette.Fits,palette,Equiv.symm_apply_apply] at h
  simpa only [Palette.Fits,thin,Thin.recover few] using h

theorem thin_optimal :
    (D.thin R).Fits L ↔ ∃ i, L.Fits ((D.thin R).label i) :=
  ⟨fun ok ↦ ⟨_,ok⟩,fun ⟨i,fit⟩ ↦ (D.thin_iff R L).mpr (D.thin_required R L i fit)⟩

def book (pos : 0 < p) (bank : Fin p → Buckets m q d) : Palette m q (p*((d+1)^R)) :=
  Palette.join pos fun i ↦ (bank i).thin R

theorem book_iff (pos : 0 < p) (bank : Fin p → Buckets m q d) :
    (book R pos bank).Fits L ↔ ∃ i, (bank i).Separated L ∧
      (Thin.ids ((bank i).marked L)).length ≤ R := by
  simp only [book,Palette.join_iff,thin_iff]

end Buckets

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
