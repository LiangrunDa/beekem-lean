module

public import Proofs.BeeKEM.PPT.Frontier.CensusBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census

open Live Live.Wide

variable {M Q n : Nat} {P : Suite}

abbrev Plan (P : Suite) (M n : Nat) := Strategy (User M) (Prompt (User M) P n)
abbrev Story (P : Suite) (M n : Nat) := Paths.Script (User M) (Prompt (User M) P n)

def shift (u : Copies.Bank P M Q) (d : Nat) (a : Plan P M n) : Plan P M n :=
  match d,a with
  | 0,a => a
  | _+1,.stop b => .stop b
  | d+1,.ask r next => .ask r fun y ↦ shift u d (next (Copies.reply u r y))

def edit (u : Copies.Bank P M Q) (d : Nat) (l : Story P M n) : Story P M n :=
  match d,l with
  | 0,l => l
  | _+1,[] => []
  | d+1,(r,y)::l => (r,Copies.reply u r y)::edit u d l

theorem shift_zero (u : Copies.Bank P M Q) (a : Plan P M n) : shift u 0 a = a := rfl

theorem shift_all (u : Copies.Bank P M Q) (a : Plan P M n) {d : Nat} (lim : a.Within d) :
    shift u d a = Copies.adapt u a := by
  induction d generalizing a with
  | zero =>
    cases a with
    | stop => rfl
    | ask => contradiction
  | succ d ih =>
    cases a with
    | stop => rfl
    | ask r next =>
      rw [shift,Copies.adapt]
      exact congrArg (Strategy.ask r) (funext fun y ↦ ih _ (lim (Copies.reply u r y)))

theorem shift_follows (u : Copies.Bank P M Q) (d : Nat) (a : Plan P M n) (l : Story P M n)
    (b : Bool) : Paths.Follows (shift u d a) l b ↔ Paths.Follows a (edit u d l) b := by
  induction d generalizing a l with
  | zero => rfl
  | succ d ih =>
    cases l with
    | nil => cases a <;> rfl
    | cons p l =>
      obtain ⟨r,y⟩ := p
      cases a with
      | stop => rfl
      | ask s next =>
        simp only [shift,edit,Paths.Follows]
        apply and_congr_right
        rintro rfl
        exact ih _ l

theorem shift_limit (u : Copies.Bank P M Q) (d : Nat) (a : Plan P M n)
    {q : Nat} (lim : a.Within q) : (shift u d a).Within q := by
  induction d generalizing a q with
  | zero => exact lim
  | succ d ih =>
    cases a with
    | stop => trivial
    | ask r next =>
      cases q with
      | zero => contradiction
      | succ q => exact fun y ↦ ih _ (lim (Copies.reply u r y))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census
