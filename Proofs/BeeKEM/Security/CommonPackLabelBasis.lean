module

public import Proofs.BeeKEM.Security.CommonPackLabelAge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α β : Type} {m q B n : Nat} {S : Labeling α m q B} {l : Location m q B}

def Location.chain : Location m q B → Nat
  | .initial .. => q+2
  | .row _ s _ => q+1-s.val

theorem Marked.support (must : S.Marked l) :
    ∃ F : Finset α, F.card ≤ l.chain ∧ (S.sample (fun a : F ↦ a.val)).Marked l := by
  classical
  suffices ∃ d ≤ l.chain, ∃ f : Fin d → α, (S.sample f).Marked l by
    obtain ⟨d,bound,f,bit⟩ := this
    refine ⟨Finset.univ.image f,Finset.card_image_le.trans ?_,bit.enlarge ?_⟩
    · simpa using bound
    intro a
    exact ⟨⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩,rfl⟩
  cases l with
  | initial i u =>
    obtain ⟨d,bound,f,_,bit⟩ := Initial.support must
    exact ⟨d,bound,f,bit⟩
  | row i s xs =>
    obtain ⟨d,bound,f,_,bit⟩ := Demand.support must
    exact ⟨d,Nat.le_sub_of_add_le bound,f,bit⟩

theorem Age.single (age : S.Age l n) :
    ∃ a : α, (S.sample (fun _ : Unit ↦ a)).Age l n := by
  cases age with
  | initial a x z leak => exact ⟨a,.initial () x z leak⟩
  | row a x z s leak seen up => exact ⟨a,.row () x z s leak seen up⟩

theorem age_support (S : Labeling α m q B) (l : Location m q B) :
    ∃ F : Finset α, F.card ≤ 1 ∧ ∀ n, S.Age l n →
      ∃ d ≤ n, (S.sample (fun a : F ↦ a.val)).Age l d := by
  classical
  by_cases h : ∃ d, S.Age l d
  · obtain ⟨a,age⟩ := (Nat.find_spec h).single
    exact ⟨{a},by simp,fun _ upper ↦
      ⟨Nat.find h,Nat.find_min' h upper,age.enlarge fun _ ↦ ⟨⟨a,by simp⟩,rfl⟩⟩⟩
  exact ⟨∅,by simp,fun n age ↦ (h ⟨n,age⟩).elim⟩

structure Witness (S : Labeling α m q B) (l : Location m q B) (f : β → α) : Prop where
  marked : S.Marked l → (S.sample f).Marked l
  age : S.Marked l → ∀ n, S.Age l n → ∃ d ≤ n, (S.sample f).Age l d

theorem Witness.enlarge {γ : Type} {f : β → α} {g : γ → α} (ok : S.Witness l f)
    (sub : ∀ b, ∃ c, g c = f b) : S.Witness l g := by
  refine ⟨fun bit ↦ (ok.marked bit).enlarge sub,?_⟩
  intro bit d age
  obtain ⟨j,le,h⟩ := ok.age bit d age
  exact ⟨j,le,h.enlarge sub⟩

theorem witness_support (S : Labeling α m q B) (l : Location m q B) :
    ∃ F : Finset α, F.card ≤ l.chain+1 ∧ S.Witness l (fun a : F ↦ a.val) := by
  classical
  by_cases bit : S.Marked l
  · obtain ⟨L,leL,need⟩ := bit.support
    obtain ⟨R,leR,minimal⟩ := S.age_support l
    refine ⟨L ∪ R,(Finset.card_union_le L R).trans (Nat.add_le_add leL leR),?_,?_⟩
    · exact fun _ ↦ need.enlarge fun a ↦ ⟨⟨a.val,Finset.mem_union_left R a.property⟩,rfl⟩
    intro _ d age
    obtain ⟨j,le,h⟩ := minimal d age
    exact ⟨j,le,h.enlarge fun a ↦ ⟨⟨a.val,Finset.mem_union_right L a.property⟩,rfl⟩⟩
  exact ⟨∅,by simp,fun h ↦ (bit h).elim,fun h ↦ (bit h).elim⟩

theorem basis [Fintype β] (S : Labeling α m q B) (list : β → Location m q B)
    (all : ∀ l, S.Marked l → ∃ b, list b = l) :
    ∃ n ≤ ∑ b, ((list b).chain+1), ∃ f : Fin n → α, Function.Injective f ∧ S.Represents f := by
  classical
  choose F size ok using fun b ↦ S.witness_support (list b)
  let L := Finset.univ.biUnion F
  let e : Fin L.card ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
  let f (a : Fin L.card) := (e a).val
  have small : L.card ≤ ∑ b, ((list b).chain+1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ size b)
  have witness (b : β) : S.Witness (list b) f := by
    apply (ok b).enlarge
    intro a
    let x : L := ⟨a.val,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,a.property⟩⟩
    exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x)⟩
  refine ⟨L.card,small,f,Subtype.val_injective.comp e.injective,?_,?_⟩
  · intro l bit
    obtain ⟨b,rfl⟩ := all l bit
    exact (witness b).marked bit
  intro l bit
  obtain ⟨b,rfl⟩ := all l bit
  exact (witness b).age bit

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
