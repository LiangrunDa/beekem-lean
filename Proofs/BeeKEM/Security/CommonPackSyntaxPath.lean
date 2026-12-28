module

public import Proofs.BeeKEM.Security.CommonPackSyntaxRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open IdealSecret

variable {U R Ω : Type} {P : Suite} {n : Nat}

def linear (b : Bool) : List (Request U) → Strategy U R
  | [] => .stop b
  | r :: rs => .ask r (fun _ ↦ linear b rs)

variable [DecidableEq U]

theorem Branch.path {b : Branch U} {a : State U} {t : Transcript U} (hit : t ∈ b.records a) :
    ∃ rs, b.Allows (linear (R := Response U P n) t.guess rs) ∧
      ∀ (s : Public.State U P), state s = a → ∀ (I : Public.Inputs U P) (k j : Nat)
        (save : Transcript U → Transcript U) (out : Public.Root U P → Bits n)
        (w : ReadTree.Policy (Bits n)),
          ((I.script k s j save (linear t.guess rs)).fill out).eval w = save t := by
  induction b generalizing a t with
  | stop z =>
    rw [records,List.mem_singleton] at hit
    subst t
    refine ⟨[],rfl,?_⟩
    rintro s rfl I k j save out w
    rw [dag_project]
    rfl
  | ask r d bs ih =>
    rw [records] at hit
    obtain ⟨i,_,chosen⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp chosen
    obtain ⟨rs,ok,ev⟩ := ih i mem
    refine ⟨r :: rs,⟨rfl,fun _ ↦ ⟨i,ok⟩⟩,?_⟩
    rintro s rfl I k j save out w
    rw [linear,Public.Inputs.script]
    dsimp only
    obtain ⟨_,eq⟩ := reading_branch out w r j (I.plain k s r)
      (fun _ ↦ I.script k (I.plain k s r).state (j + r.cost)
        (fun t ↦ save (t.record r (I.plain k s r))) (linear y.guess rs))
    rw [actual_record I k]
    exact eq.trans (ev _ (next I k r s).symm I k (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k s r))) out w)

variable {F : Form U} {t : Transcript U}

theorem Form.path (hit : t ∈ F.records) :
    ∃ rs, F.Allows (fun _ ↦ linear (R := Response U P n) t.guess rs) ∧
      ∀ (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
        (w : ReadTree.Policy (Bits n)),
        ((I.tree (fun _ ↦ linear t.guess rs) k).fill out).eval w = t := by
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨rs,ok,ev⟩ := Branch.path (P := P) (n := n) mem
  exact ⟨rs,fun _ ↦ ⟨i,ok⟩,fun I k out w ↦ ev (none,∅) rfl I k 0 id out w⟩

theorem Form.records_iff (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (w : ReadTree.Policy (Bits n)) :
    t ∈ F.records ↔ ∃ A, F.Allows A ∧ ((I.tree A k).fill out).eval w = t := by
  constructor
  · intro hit
    obtain ⟨rs,ok,ev⟩ := Form.path (P := P) (n := n) hit
    exact ⟨_,ok,ev I k out w⟩
  rintro ⟨A,ok,rfl⟩
  exact ok.tree out w I k

theorem Form.scored_iff (k : Nat) (D : Data U Ω P n) (f : Transform Ω n)
    (x : Ω) (y : Nat → Bits n) (world : Nat → Bool) :
    t ∈ F.scored k ↔ ∃ A, F.Allows A ∧
      Game.Accept k true ((D.derived f).game.run A k world (x,y)) ∧
      Public.visible ((D.derived f).game.run A k world (x,y)) = t := by
  constructor
  · intro hit
    obtain ⟨mem,win⟩ := (mem_scored k _).mp hit
    obtain ⟨rs,ok,ev⟩ := Form.path (P := P) (n := n) mem
    have eq : Public.visible ((D.derived f).game.run (fun _ ↦ linear t.guess rs) k world (x,y)) = t := by
      rw [D.derived_tree,ev]
    rw [← eq] at win
    exact ⟨_,ok,win,eq⟩
  rintro ⟨A,ok,win,rfl⟩
  exact ok.scored k D f x y world win

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
