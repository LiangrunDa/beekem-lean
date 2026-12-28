module

public import Proofs.BeeKEM.Security.CommonPackSyntaxTree
public import Proofs.BeeKEM.Security.LiveDerivedTree
public import Proofs.BeeKEM.Security.CostPredicate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open IdealSecret

variable {U Ω T : Type} {P : Suite} {n : Nat}

abbrev Response (U : Type) (P : Suite) (n : Nat) := Controller.Reply n (Reply U P)

variable (out : Public.Root U P → Bits n) (w : ReadTree.Policy (Bits n))

theorem reading_branch (r : Request U) (j : Nat) (a : Public.Frame U P)
    (go : Response U P n → Public.Program U P n T) :
    ∃ y, ((Public.reading r j a go).fill out).eval w = ((go y).fill out).eval w := by
  rw [Public.reading]
  cases a.reply with
  | inl z => exact ⟨.inl z,rfl⟩
  | inr z =>
    cases z with
    | none => exact ⟨.inr none,rfl⟩
    | some p =>
      cases r with
      | challenge => exact ⟨.inr (some (w (p.op-1) j (out p))),rfl⟩
      | _ => exact ⟨.inr (some (out p)),rfl⟩

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)

theorem Branch.Allows.run {b : Branch U} {a : Strategy U (Response U P n)} (h : b.Allows a)
    (s : Public.State U P) (j : Nat) (save : Transcript U → T) :
    ∃ t ∈ b.records (state s), ((I.script k s j save a).fill out).eval w = save t := by
  induction b generalizing a s j save with
  | stop b =>
    cases a with
    | ask => contradiction
    | stop z =>
      rw [Allows] at h
      subst z
      refine ⟨⟨dag (state s),[],b,false⟩,List.mem_singleton_self _,?_⟩
      rw [dag_project]
      rfl
  | ask r d bs ih =>
    cases a with
    | stop => contradiction
    | ask r' go =>
      rw [Allows] at h
      obtain ⟨rfl,all⟩ := h
      rw [Public.Inputs.script]
      dsimp only
      obtain ⟨y,eq⟩ := reading_branch out w r j (I.plain k s r)
        (fun z ↦ I.script k (I.plain k s r).state (j + r.cost)
          (fun t ↦ save (t.record r (I.plain k s r))) (go z))
      obtain ⟨i,ok⟩ := all y
      obtain ⟨t,mem,ev⟩ := ih i ok (I.plain k s r).state (j + r.cost)
        (fun t ↦ save (t.record r (I.plain k s r)))
      refine ⟨t.record r (step (state s) r),?_,?_⟩
      · rw [records]
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr
          ⟨t,by rw [next I k]; exact mem,rfl⟩⟩
      · rw [actual_record I k]
        exact eq.trans ev

variable {F : Form U} {A : Game.Player U (Response U P n)}

theorem Form.Allows.tree (h : F.Allows A) :
    ((I.tree A k).fill out).eval w ∈ F.records := by
  obtain ⟨i,ok⟩ := h (.inl (.ready I.initial))
  obtain ⟨t,mem,eq⟩ := ok.run out w I k (none,∅) 0 (id : Transcript U → Transcript U)
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,eq.symm ▸ mem⟩

variable (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (t : Nat → Bits n) (world : Nat → Bool)

theorem Form.Allows.derived (h : F.Allows A) :
    Public.visible ((D.derived f).game.run A k world (x,t)) ∈ F.records := by
  rw [D.derived_tree]
  exact h.tree _ _ _ _

def Form.scored (F : Form U) (k : Nat) := F.records.filter fun a ↦
  a.guess && (Cost.check a.dag k a.log).value

theorem Form.mem_scored (r : Transcript U) :
    r ∈ F.scored k ↔ r ∈ F.records ∧ Game.Accept k true r := by
  simp only [scored,List.mem_filter,Bool.and_eq_true,Cost.check_iff,Game.Accept,and_comm]

theorem Form.Allows.scored (h : F.Allows A)
    (yes : Game.Accept k true ((D.derived f).game.run A k world (x,t))) :
    Public.visible ((D.derived f).game.run A k world (x,t)) ∈ F.scored k :=
  (mem_scored _ _).mpr ⟨h.derived k D f x t world,yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
