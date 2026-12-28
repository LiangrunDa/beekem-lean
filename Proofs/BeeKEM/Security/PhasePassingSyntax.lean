module

public import Proofs.BeeKEM.Security.PhasePassingMenu
public import Proofs.BeeKEM.Security.CommonPackTake

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Passing

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

variable {U R S Ω : Type}

inductive Kind (U : Type) where
  | create (x : U)
  | invite (x : U)
  | rotate (x : U)
  | revealState (x : U)
  | other
  deriving DecidableEq

def label : Request U → Kind U
  | .create a _ => .create a
  | .add _ x => .invite x
  | .update a => .rotate a
  | .compromise x => .revealState x
  | _ => .other

def fromLog : Query U → Kind U
  | .create a _ => .create a
  | .add _ x _ => .invite x
  | .update a _ => .rotate a
  | .compromise x _ => .revealState x
  | _ => .other

theorem record (r : Request U) (v : Answer S R) : fromLog (r.record v) = label r := by
  cases r <;> rfl

def Division (x : U) (pre post : List (Kind U)) : Prop :=
  (∀ a, Kind.revealState a ∈ pre ++ post → a = x) ∧
  Kind.rotate x ∉ pre ∧ Kind.invite x ∉ pre ∧
  (∀ a, Kind.rotate a ∈ pre → Kind.create x ∉ pre ++ post) ∧
  ∀ a, Kind.rotate a ∈ post → a = x

def Legal (path : List (Kind U)) : Prop :=
  (∀ x, Kind.revealState x ∉ path) ∨
    ∃ x pre post, path = pre ++ post ∧ Division x pre post

theorem Legal.single {path : List (Kind U)} {x : U}
    (leaks : ∀ a, Kind.revealState a ∈ path → a = x)
    (turns : ∀ a, Kind.rotate a ∈ path → a = x) : Legal path :=
  .inr ⟨x,[],path,rfl,leaks,by simp,by simp,by simp,turns⟩

def Follows (pre : List (Kind U)) : Strategy U R → Prop
  | .stop b => b = true → Legal pre
  | .ask r next => ∀ y, Follows (pre ++ [label r]) (next y)

def Allowed (A : Game.Player U R) : Prop := ∀ y, Follows [] (A y)

theorem Follows.trace (G : Game U Ω S R) (k : Nat) (ω : Ω) (w : Nat → Bool)
    {pre : List (Kind U)} {a : Strategy U R} (ok : Follows pre a) (j : Nat) (st : S) :
    let t := G.execute k ω w j st a
    t.guess = true → Legal (pre ++ t.log.map fromLog) := by
  induction a generalizing pre j st with
  | stop b => simpa only [Follows,Game.execute,List.map_nil,List.append_nil] using ok
  | ask r next ih =>
    let v := G.call k ω st r (if r.cost = 0 then none else some (w j))
    have rest := ih v.reply (ok v.reply) (j+r.cost) v.state
    simp only [Game.execute,Transcript.record,List.map_cons,record]
    simpa only [List.append_assoc,List.singleton_append] using rest

theorem Allowed.log {A : Game.Player U R} (ok : Allowed A)
    (G : Game U Ω S R) (k : Nat) (ω : Ω) (w : Nat → Bool) :
    let t := G.run A k w ω
    t.guess = true → Legal (t.log.map fromLog) :=
  Follows.trace G k ω w (ok (G.init k ω).2) 0 (G.init k ω).1

end Passing
end Proofs.BeeKEM.Security.Live.Phase
