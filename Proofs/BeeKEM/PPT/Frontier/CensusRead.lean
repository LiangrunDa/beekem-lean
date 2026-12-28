module

public import Proofs.BeeKEM.PPT.Frontier.CensusPivot

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census

open Live

variable {U : Type}

def Reads (j : Nat) (l : Line U) : Prop :=
  ∃ (pre post : Line U) (u : U) (c : Nat), l = pre ++ .challenge u c :: post ∧
    (pre.map Request.cost).sum = j

namespace Board

variable {P : Suite} {n r : Nat} [DecidableEq U] (B : Board U P n) (A : Voters U P n r)

private theorem script_no_read (j : Nat) (s : Public.State U P) (offset : Nat) (l : Line U)
    (h : ∀ d, Reads d l → offset + d ≠ j) :
    (B.pivot (j+1)).script false s offset l = (B.pivot j).script false s offset l := by
  induction l generalizing s offset with
  | nil => rfl
  | cons x l ih =>
    have tail (d : Nat) (rd : Reads d l) : offset + x.cost + d ≠ j := by
      rw [Nat.add_assoc]
      apply h
      obtain ⟨pre,post,u,c,rfl,rfl⟩ := rd
      exact ⟨x :: pre,post,u,c,rfl,by rw [List.map_cons,List.sum_cons]⟩
    have same (a : Public.Frame U P) :
        Before.response B.output ((B.pivot (j+1)).policy false) x offset a =
          Before.response B.output ((B.pivot j).policy false) x offset a := by
      cases x <;> try rfl
      rename_i u c
      have ne := h 0 ⟨[],l,u,c,rfl,rfl⟩
      have eq : (offset < j+1) = (offset < j) := propext (by omega)
      simp only [Before.response,pivot,eq]
    rw [script,script]
    dsimp only
    rw [ih _ _ tail]
    exact congrArg (fun y ↦ (x,y) :: _) (same _)

theorem freq_no_read (j : Nat) (l : Line U) (h : ¬ Reads j l) :
    (B.pivot (j+1)).freq A false l = (B.pivot j).freq A false l := by
  rw [freq,freq,votes,votes,B.script_no_read]
  intro d rd eq
  rw [Nat.zero_add] at eq
  exact h (eq ▸ rd)

end Board

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census
