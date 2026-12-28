module

public import Proofs.BeeKEM.PPT.Frontier.ScreenFinal
public import Proofs.BeeKEM.Security.SelectLevelsPublic

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

abbrev Tags (M Q h : Nat) := HeaderLog.Classes (Evidence.separate M Q h)

abbrev symbol (a : Wide.Address M Q h) : Tags M Q h := HeaderLog.label _ a

theorem symbol_bijective : Function.Bijective (symbol (M := M) (Q := Q) (h := h)) := by
  constructor
  · intro a b eq
    have same := congrArg Subtype.val eq
    have mem : a ∈ HeaderLog.fiber (Evidence.separate M Q h) a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true rfl⟩
    change HeaderLog.fiber _ a = HeaderLog.fiber _ b at same
    rw [same] at mem
    exact (of_decide_eq_true (Finset.mem_filter.mp mem).2).symm
  · rintro ⟨f,a,rfl⟩
    exact ⟨a,rfl⟩

noncomputable def num (M Q h : Nat) : Tags M Q h ≃ Wide.Index M Q h :=
  (Equiv.ofBijective symbol symbol_bijective).symm.trans (Wide.code M Q h)

abbrev Scheme (M Q h : Nat) := Header.labels (Tags M Q h)

noncomputable def wire (M Q h : Nat) : Wire (fun _ ↦ Scheme M Q h) where
  pk _ := ⟨fun x ↦ unaryWord (num M Q h x).val, by
    intro x y e
    apply (num M Q h).injective
    exact Fin.ext (encUnary.injective e)⟩
  ct _ := ⟨fun _ ↦ [], fun _ _ _ ↦ Subsingleton.elim _ _⟩

theorem symbol_value (a : Wide.Address M Q h) :
    (wire M Q h).pk 0 (symbol a) = unaryWord (Wide.code M Q h a).val := by
  simp only [wire, Function.Embedding.coeFn_mk, num, Equiv.trans_apply,
    Equiv.ofBijective_symm_apply_apply]

abbrev network (h : Nat) (g : DAG) (qs : List (Query (User M))) (Q n : Nat) :=
  HeaderLog.network (symbol (Q := Q) (h := h)) g qs (HeaderLog.replay symbol g qs n)

noncomputable def messages (M Q h : Nat) (g : DAG) (qs : List (Query (User M))) (n : Nat) :=
  msgArray (wire M Q h) 0 Q (network h g qs Q n)

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
