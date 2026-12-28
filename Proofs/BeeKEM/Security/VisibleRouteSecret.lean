module

public import Proofs.BeeKEM.Security.VisibleRoutePrefixScore
public import Proofs.BeeKEM.Security.VisibleRouteRepeated

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret

open IdealSecret SingleChallenge Agreement

variable {m n : Nat} {Ω : Type} {P : Suite} {k a d : Nat}

def reply (fill : P.SK) (a d : Nat) :
    Request (User m) → Response (User m) P n → Response (User m) P n
  | .compromise x, .inl (.snapshot v) =>
    if Prefix.index d x < a ∨ lit v = true then .inl (.snapshot v)
    else .inl (.snapshot {v with held := Redact.cover fill 0 v.held})
  | _, y => y

def adapt (fill : P.SK) (a d : Nat) :
    Strategy (User m) (Response (User m) P n) → Strategy (User m) (Response (User m) P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦ adapt fill a (d+1) (next (reply fill a d r y))

def player (fill : P.SK) (a : Nat) (A : Veil.Player (User m) P n) :
    Veil.Player (User m) P n := fun y ↦ adapt fill a 0 (A y)

theorem record (g : Veil.Cache (User m) P) (r : Request (User m))
    (y : Response (User m) P n) :
    Veil.record g r (Prefix.trim a d r y) = Veil.record g r y := by
  cases r with
  | compromise =>
    rw [Prefix.trim]
    split
    · rfl
    rcases y with y|_
    · cases y with
      | snapshot =>
        rw [strip]
        split <;> cases g <;> rfl
      | _ => rfl
    · rfl
  | _ => rfl

theorem one (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (st : Backend (User m) Ω P) (r : Request (User m)) (b : Bool)
    (src : D.Sourced st.1.1) :
    let y := ((D.derived f).game.call k ω st r (resulting r b)).reply
    Redact.rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project r
      (Prefix.trim a d r y) = reply fill a d r y := by
  cases r with
  | compromise x =>
    let y : Response (User m) P n := .inl (.snapshot (D.snapshot st.1.1 k x))
    change Redact.rebuild fill k (.inl (.ready (D.initial st.1.1.seed))) st.1.1.project
      (.compromise x) (Prefix.trim a d (.compromise x) y) = reply fill a d (.compromise x) y
    have bound := D.snapshot_bound st.1.1 k x
    have full := Redact.restored fill k _ bound
    rw [List.take_of_length_le bound,Redact.finished _ _ _ bound] at full
    have blank := Redact.restored fill 0 _ bound
    rw [List.take_zero] at blank
    by_cases openKey : Prefix.index d x < a
    · simp only [y,Prefix.trim,Redact.rebuild,Redact.published _ _ _ _ src,
        full,reply,openKey,true_or,ite_true]
    by_cases litKey : lit (D.snapshot st.1.1 k x) = true
    · simp only [y,Prefix.trim,ite_eq_right openKey,strip,Redact.rebuild,
        Redact.published _ _ _ _ src,full,reply,litKey,or_true,ite_true]
    simp only [y,Prefix.trim,strip,Redact.rebuild,
      Redact.published _ _ _ _ src,blank,reply,openKey,litKey,false_or,Bool.false_eq_true,ite_false]
  | _ => rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Secret
