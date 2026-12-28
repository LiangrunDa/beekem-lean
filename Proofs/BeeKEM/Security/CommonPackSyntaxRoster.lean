module

public import Proofs.BeeKEM.Security.CommonPackFeatureMain
public import Proofs.BeeKEM.Security.GeneralHeaderTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

abbrev UnitSuite := Header.labels Unit

variable {U : Type} {P : Suite}

def erase : Message U P → Message U UnitSuite
  | .add x _ => .add x ()
  | .remove x _ => .remove x []
  | .update x _ _ => .update x ⟨(),[]⟩ []

def skeleton (N : Network U P) : Network U UnitSuite where
  dag := N.dag
  creator := N.creator
  initial := ()
  msg i := erase (N.msg i)

theorem adds (a : Message U P) (x : U) : (erase a).Adds x ↔ a.Adds x := by
  cases a <;> rfl

theorem removes (a : Message U P) (x : U) : (erase a).Removes x ↔ a.Removes x := by
  cases a <;> rfl

variable [DecidableEq U]

theorem fill_member (t : Tree U P) (u x : U) (p : P.PK) (mem : t.Member x) :
    (t.fill u p).Member x := by
  induction t with
  | empty => simp [Tree.Member,Tree.key] at mem
  | node a b w ih jh =>
    rw [Tree.member_node] at mem
    rw [Tree.fill]
    split_ifs
    · exact Tree.member_node.mpr (mem.imp_right jh)
    · exact Tree.member_node.mpr (mem.imp_left ih)
    exact Tree.member_node.mpr mem
  | _ => exact mem

theorem add_member (t : Tree U P) (u x : U) (p : P.PK) :
    (t.addMember u p).Member x ↔ t.Member x ∨ x = u := by
  by_cases same : x = u
  · subst x
    refine iff_of_true ?_ (.inr rfl)
    cases h : t.key u with
    | none => exact ⟨p,by rw [Tree.key_add _ _ _ _ h,ite_eq_left rfl]⟩
    | some z =>
      rw [Tree.addMember,Tree.Member,Tree.key_grow]
      exact fill_member _ _ _ _ ⟨z,by rw [Tree.key_grow,h]⟩
  simp [Tree.Member,Tree.addMember,Tree.key_fill_other _ _ same,same]

theorem apply_member (t : Tree U P) (a : Message U P) (x : U) :
    (a.apply t).Member x ↔ (t.Member x ∨ a.Adds x) ∧ ¬ a.Removes x := by
  cases a with
  | add u p => simpa [Message.apply,Message.Adds,Message.Removes] using add_member t u x p
  | remove u _ =>
    by_cases same : x = u <;>
      simp [Message.apply,Tree.Member,Tree.key_remove,Message.Adds,Message.Removes,same]
  | update u path _ =>
    simp only [Message.apply,Tree.Member,Tree.key_install,Message.Adds,Message.Removes,or_false,
      not_false_eq_true,and_true]
    split
    · rename_i h
      rw [h.1]
      exact iff_of_true ⟨_,rfl⟩ (Option.ne_none_iff_exists'.mp h.2)
    rfl

omit [DecidableEq U] in
theorem payload (N : Network U P) (s : View) :
    (skeleton N).payload s = (N.payload s).map erase := by
  simp only [Network.payload,List.map_map,skeleton,Function.comp_def]

theorem member (N : Network U P) (s : View) (x : U) :
    ((skeleton N).materialize s).Member x ↔ (N.materialize s).Member x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases live : s.Nonempty
    · have before := ih _ (N.dag.prior_lt live)
      conv_lhs => rw [Network.materialize,dite_eq_left live]
      conv_rhs => rw [Network.materialize,dite_eq_left live]
      simp only [show (skeleton N).dag = N.dag from rfl]
      split
      · simp only [apply_member,before,show (skeleton N).msg = fun i ↦ erase (N.msg i) from rfl,
          adds,removes]
      simp [Batch.membership,payload,adds,removes,before]
    rw [Finset.not_nonempty_iff_eq_empty.mp live,Network.start,Network.start]
    simp [Tree.Member,Tree.key,Tree.createGroup,skeleton]

theorem present (N : Network U P) (s : View) (x : U) :
    (((skeleton N).materialize s).key x).isSome = ((N.materialize s).key x).isSome := by
  rw [Bool.eq_iff_iff,Option.isSome_iff_exists,Option.isSome_iff_exists]
  exact member N s x

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
