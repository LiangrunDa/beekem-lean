module

public import Proofs.BeeKEM.PPT.Frontier.CensusShift
public import Proofs.BeeKEM.PPT.Frontier.CensusLine

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census

open Live Live.Wide

def Asks {U : Type} (i : Nat) (l : Line U) : Prop :=
  ∃ (pre post : Line U) (u : U), l = pre ++ .compromise u :: post ∧ pre.length = i

namespace Board

variable {M Q n r : Nat} {P : Suite} (B : Board (User M) P n)
    (A : Voters (User M) P n r) (Y : Fin r → Copies.Bank P M Q)

private theorem edit_no_ask (u : Copies.Bank P M Q) (b : Bool)
    (s : Public.State (User M) P) (j i : Nat) (l : Line (User M)) (h : ¬ Asks i l) :
    edit u (i+1) (B.script b s j l) = edit u i (B.script b s j l) := by
  induction i generalizing s j l with
  | zero =>
    cases l with
    | nil => rfl
    | cons req l =>
      cases req with
      | compromise x => exact (h ⟨[],l,x,rfl,rfl⟩).elim
      | _ => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons req l =>
      have tail : ¬ Asks i l := by
        rintro ⟨pre,post,x,rfl,len⟩
        exact h ⟨req::pre,post,x,rfl,congrArg Nat.succ len⟩
      simp only [script,edit,ih _ _ _ tail]

theorem freq_no_ask (i : Nat) (l : Line (User M)) (h : ¬ Asks i l) (b : Bool) :
    B.freq (fun a ↦ shift (Y a) (i+1) (A a)) b l =
      B.freq (fun a ↦ shift (Y a) i (A a)) b l := by
  classical
  have eq : B.votes (fun a ↦ shift (Y a) (i+1) (A a)) b l =
      B.votes (fun a ↦ shift (Y a) i (A a)) b l := by
    unfold votes Paths.count
    refine congrArg Finset.card (Finset.filter_congr fun a _ ↦ ?_)
    rw [shift_follows,shift_follows,B.edit_no_ask (Y a) b (none,∅) 0 i l h]
  rw [freq,freq,eq]

end Board

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census
