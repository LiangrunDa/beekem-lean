module

public import Proofs.BeeKEM.PPT.Frontier.PolarBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar

open Live Live.Wide Live.Wide.Select Levels
open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat}

private theorem tail_agrees {p v : ReadTree.Policy (Bits n)} {j : Nat}
    (r : Request U) (a : Public.Frame U P) {l : List (Query U)}
    (ok : Agrees p v j (r.record a :: l)) : Agrees p v (j+r.cost) l := by
  cases r with
  | challenge u c =>
    intro d i hit x
    rw [Request.cost,Nat.add_assoc,Nat.add_comm 1]
    exact ok (d+1) i hit x
  | _ => exact ok

private theorem response_eq (o : Public.Root U P → Bits n) {p v : ReadTree.Policy (Bits n)}
    {j : Nat} (r : Request U) (a : Public.Frame U P) (addr : Public.Addressed a)
    {l : List (Query U)} (ok : Agrees p v j (r.record a :: l)) :
    Before.response o v r j a = Before.response o p r j a := by
  cases r with
  | challenge u c =>
    cases eq : a.reply with
    | inl => simp [Before.response,eq]
    | inr y =>
      cases y with
      | none => simp [Before.response,eq]
      | some w =>
        have same : p (w.op-1) j (o w) = v (w.op-1) j (o w) := by
          rw [addr w eq]
          exact ok 0 _ rfl _
        simp only [Before.response,eq,Sum.map_inr,Option.map_some,same]
  | _ => rfl

variable [DecidableEq U]

theorem play_eq (o : Public.Root U P → Bits n) (p v : ReadTree.Policy (Bits n))
    (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Live.Reply U P)))
    (ok : Agrees p v j (Before.play o p I k s j a).log) :
    Before.play o v I k s j a = Before.play o p I k s j a := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    let f := I.plain k s r
    let y := Before.response o p r j f
    let t := Before.play o p I k f.state (j+r.cost) (next y)
    change Agrees p v j (r.record f :: t.log) at ok
    have same := response_eq o r (I.plain k s r) (I.addressed k s r) ok
    have rest := ih y f.state (j+r.cost) (tail_agrees r f ok)
    simp only [Before.play,same]
    exact congrArg (fun x : Transcript U ↦ x.record r f) rest

theorem view_eq (D : Data U Ω P n) (F : Transform Ω n) (k : Nat)
    (A : Veil.Player U P n) (x : Ω) (p v : ReadTree.Policy (Bits n))
    (ok : Agrees p v 0 (Screen.view D F k A x p).log) :
    Screen.view D F k A x v = Screen.view D F k A x p := by
  simp only [Screen.view,Data.derivedView,Public.Inputs.tree,Before.eval,id_eq] at ok ⊢
  exact play_eq _ _ _ _ _ _ _ _ ok

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Polar
