module

public import Proofs.BeeKEM.Security.SelectLevelsRetentionHall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing

open Finset

variable {α : Type*} {p : α → α → Prop} {T L : Finset α} {G : Finset (α × α)} {d R : Nat}

variable [DecidableEq α]

def graph (T : Finset α) (f : T → α ⊕ Fin d) :=
  (T ×ˢ T).filter fun e ↦ ∃ x : T, x.val = e.1 ∧ f x = Sum.inl e.2

variable {f : T → α ⊕ Fin d}

theorem graph_matching [DecidableRel p] (inj : Function.Injective f)
    (valid : ∀ x, f x ∈ offers p T d x) : Matching p T (graph T f) := by
  constructor
  · intro a ha b hb eq
    obtain ⟨x,xa,fx⟩ := (mem_filter.mp ha).2
    obtain ⟨y,yb,fy⟩ := (mem_filter.mp hb).2
    obtain rfl : x = y := Subtype.ext (xa.trans (eq.trans yb.symm))
    exact Prod.ext eq (Sum.inl.inj (fx.symm.trans fy))
  · intro a ha b hb eq
    obtain ⟨x,xa,fx⟩ := (mem_filter.mp ha).2
    obtain ⟨y,yb,fy⟩ := (mem_filter.mp hb).2
    have same : f x = f y := fx.trans ((congrArg Sum.inl eq).trans fy.symm)
    obtain rfl := inj same
    exact Prod.ext (xa.symm.trans yb) eq
  intro e he
  obtain ⟨inside,x,hx,fx⟩ := mem_filter.mp he
  have ok := valid x
  rw [fx,offers,inl_mem_disjSum,mem_filter,hx] at ok
  exact ⟨(mem_product.mp inside).1,ok⟩

theorem graph_size [DecidableRel p] (inj : Function.Injective f)
    (valid : ∀ x, f x ∈ offers p T d x) : T.card ≤ (graph T f).card + d := by
  let U := univ.image f
  have sub : U.toLeft ⊆ (graph T f).image Prod.snd := by
    intro b hb
    obtain ⟨x,_,fx⟩ := mem_image.mp (mem_toLeft.mp hb)
    have ok := valid x
    rw [fx,offers,inl_mem_disjSum] at ok
    have edge : (x.val,b) ∈ graph T f := mem_filter.mpr
      ⟨mem_product.mpr ⟨x.property,(mem_filter.mp ok).1⟩,x,rfl,fx⟩
    exact mem_image.mpr ⟨_,edge,rfl⟩
  have right : U.toRight.card ≤ d := by simpa using card_le_univ U.toRight
  have size : U.card = T.card := by
    rw [show U = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  rw [← size,← card_toLeft_add_card_toRight]
  exact Nat.add_le_add ((card_le_card sub).trans card_image_le) right

theorem matching_of_bound (upper : ∀ L ⊆ T, Clear p L → L.card ≤ d) :
    ∃ G, Matching p T G ∧ T.card ≤ G.card + d := by
  classical
  obtain ⟨f,inj,valid⟩ := assignment upper
  exact ⟨_,graph_matching inj valid,graph_size inj valid⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Retention.Pairing
